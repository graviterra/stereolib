import TetraStereo.Engine.RingRetainedStereoDecision
import TetraStereo.Engine.RingMonoalkeneReport

/-! Compare multiple occurrence-relative tetrahedral hands on an alkene ligand.
The compiler supplies the local and complete through-Rule-3 sibling priorities.
Every later pass keeps equivalent siblings together until a chemical difference
orders them. -/
namespace TetraStereo.Engine.RingAlkeneDonors
open OneCenter RingStereoSiblingPass RingRetainedStereoDecision
open LocalizedGenericMarkedRecalculation (Geometry readback? mirror)

structure Ray where
  atom : Nat
  priority : Nat
  child : Option Nat
  deriving Repr, DecidableEq

inductive Site where
  | absent
  | fixed (atoms : List Nat)
  | dependent (rays : List Ray)
  deriving Repr, DecidableEq

/-- A tied ray can read only a completed child profile. Child indices select
physical incidences; all ordering comes from the earlier rules and the actual
stereo comparison. Equal complete rays force an achiral occurrence. -/
private def rayOrder? (cs : List ArmProfile) (rev : Bool) (rays : List Ray) :
    Option (Option (List Nat)) := do
  let cmp := fun (a b : Ray) => do
    if a.priority != b.priority then return compare a.priority b.priority
    if a.atom == b.atom then return Ordering.eq
    let x ← cs[← a.child]?
    let y ← cs[← b.child]?
    let res ← if rev then decide? x.reflect y.reflect true else decide? x y false
    return compare res.score 0
  let ranked ← rays.mapM fun ray => do
    let row ← rays.mapM (cmp ray)
    return ((row.count .gt),ray.atom,row.count .eq)
  if ranked.any (fun r => r.2.2 > 1) then return none
  let ranks := CentresRing.replayListSort (fun a b => a.1 ≥ b.1) ranked
  let [a,b,c,d] := ranks | none
  guard ([a.1,b.1,c.1,d.1] == [3,2,1,0])
  return some [a.2.1,b.2.1,c.2.1,d.2.1]

abbrev Hands := List Nat → Option RS

private def Site.labels? (read : Hands) (cs : List ArmProfile) : Site → Option (Option RingNestedActivePair.Labels)
  | .absent => some none
  | .fixed atoms => do
    let h ← read atoms
    return some (.chiral h,.chiral h.swap)
  | .dependent rays => do
    match ← rayOrder? cs false rays, ← rayOrder? cs true rays with
    | none,none => return none
    | some order,some reflected =>
      let a ← read order
      let b := (← read reflected).swap
      if a == b then return some (.pseudoasymmetric (pseudoRSOfRS a),.pseudoasymmetric (pseudoRSOfRS b))
      return some (.chiral a,.chiral b)
    | _,_ => none

/- Each edge carries the ranks of its child in the parent's two earlier-rule
orders. A tie has the same rank for every member, regardless of atom numbering. -/
mutual
  inductive Tree where
    | node (site : Site) (children : Forest)
  inductive Forest where
    | nil
    | cons (shallow deep : Nat) (child : Tree) (rest : Forest)
end
deriving instance DecidableEq for Tree, Forest
deriving instance Repr for Tree, Forest

def Forest.ofList : List (Nat × Nat × Tree) → Forest
  | [] => .nil
  | (s,d,t)::rest => .cons s d t (ofList rest)

private def Forest.entries : Forest → List (Nat × Nat × Tree)
  | .nil => []
  | .cons s d t rest => (s,d,t)::rest.entries

/-- The same stable sibling order with structural recursion for closed
kernel computations. Its compiled implementation uses the library sort. -/
private def siblingOrder {α κ : Type} [LinearOrder κ] (key : α → κ) (xs : List α) :=
  CentresRing.replayListSort (fun a b => decide (key b ≤ key a)) xs

private theorem siblingOrder_eq {α κ : Type} [LinearOrder κ] (key : α → κ) (xs : List α) :
    siblingOrder key xs = order key xs := CentresRing.replayListSort_eq ..

private def packProfile (sh de : Nat) (cs : List ArmProfile) (labs : Option RingNestedActivePair.Labels) :
    ArmProfile := Id.run do
  let h := RingNestedActivePair.upper (labs.map Prod.fst)
  let us := cs.map ArmProfile.unit
  let unit : Branch := ⟨[sh],[[[de]]],RingNestedActivePair.unit (labs.map Prod.fst),
    rows (siblingOrder Branch.shallow us) (siblingOrder Branch.deep us)⟩
  let pass := fun (prior : Branch) (value : Nat) (kids : List Branch) =>
    RingRetainedStereoRefinement.extend prior value (siblingOrder Branch.shallow kids) (siblingOrder Branch.deep kids)
  let pair := fun (seed : RS) => pass unit (h == some seed).toNat (cs.map fun c => c.localPair seed)
  let lower := pass unit (RingNestedActivePair.lower (labs.map Prod.fst)) (cs.map ArmProfile.lower)
  let fixed := fun (seed : RS) => pass lower (h == some seed).toNat (cs.map fun c => c.fixedPair seed)
  return ⟨unit,RingRetainedReferenceGroup.joinHits labs (cs.map fun c => (c.unit,c.hits)),
    pair .R,pair .S,lower,fixed .R,fixed .S⟩

private def profile? (read : Hands) : Nat → Nat → Nat → Tree → Option ArmProfile
  | 0,_,_,_ => none
  | n+1,sh,de,.node frame children => do
    let cs ← children.entries.mapM fun (a,b,c) => profile? read n a b c
    return packProfile sh de cs (← frame.labels? read cs)

/-- With one donor per occupied sphere, each ligand has a unique reference.
The sequence retains the position of every subsequent like/unlike pair. -/
def pairWord (reference : RS) (tail : List RS) := tail.map (fun h => h == reference)

theorem pairWord_complete (s t : RS) (xs ys : List RS) :
    pairWord s xs = pairWord t ys ↔ ys = xs.map (fun h => if s = t then h else h.swap) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pairWord]
  | cons h xs ih =>
    cases ys with
    | nil => simp [pairWord]
    | cons k ys =>
      change ((h == s) :: pairWord s xs = (k == t) :: pairWord t ys) ↔ _
      simp only [List.map_cons,List.cons.injEq,ih]
      cases s <;> cases t <;> cases h <;> cases k <;> simp [RS.swap]

/-- On an exhaustive Rule 4b tie, the entire donor sequence is fixed up to a
common reflection. Opposite references give Rule 5 and equal references a tie. -/
def orderedFirst? (s t : RS) (xs ys : List RS) : Option Bool :=
  match compare (pairWord s xs) (pairWord t ys) with
  | .gt => some true
  | .lt => some false
  | .eq => if s == t then none else some (s == .R)

theorem orderedFirst_tied (s t : RS) (xs ys : List RS) (h : pairWord s xs = pairWord t ys) :
    orderedFirst? s t xs ys = (if s == t then none else some (s == .R)) := by
  simp [orderedFirst?,h]

inductive End where
  | ranked
  | hands (first second : List Nat)
  | ordered (first second : List (List Nat))
  | donors (depth : Nat) (first second : Tree)
  deriving Repr, DecidableEq, Inhabited

/-- First deciding rule and signed priority of two complete occurrence trees
in the given geometry. A successful zero is an exact tie. -/
def compareHands? (d : Nat) (x y : Tree) (read : Hands) : Option Result := do
  decide? (← profile? read d 0 0 x) (← profile? read d 0 0 y) false

def compareTrees? (d : Nat) (x y : Tree) (g : Geometry) : Option Result :=
  compareHands? d x y (readback? g)

theorem compareTrees_first {d : Nat} {x y : Tree} {g : Geometry} {k : Result} :
    compareTrees? d x y g = some k ↔
      ∃ l r, profile? (readback? g) d 0 0 x = some l ∧ profile? (readback? g) d 0 0 y = some r ∧
        First l r false k := by
  cases lx : profile? (readback? g) d 0 0 x <;> cases ry : profile? (readback? g) d 0 0 y <;>
    simp [compareTrees?,compareHands?,lx,ry,first_iff]

private theorem bind_extends {α β : Type} {x y : Option α} {f g : α → Option β}
    (left : ∀ a, x = some a → y = some a)
    (right : ∀ a b, f a = some b → g a = some b) (b : β) (ok : x.bind f = some b) :
    y.bind g = some b := by
  obtain ⟨a,h,v⟩ := Option.bind_eq_some_iff.mp ok
  rw [left a h]
  exact right a b v

private theorem mapM_extends {α β : Type} (xs : List α) {f g : α → Option β}
    (each : ∀ a b, f a = some b → g a = some b) (ys : List β) :
    xs.mapM f = some ys → xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil => exact id
  | cons a xs ih =>
    simp only [List.mapM_cons]
    apply bind_extends (each a)
    intro b
    apply bind_extends ih
    exact fun _ _ => id

private theorem labels_extend {f g : Hands} (extendsRead : ∀ a b, f a = some b → g a = some b)
    (cs : List ArmProfile) (site : Site) (out : Option RingNestedActivePair.Labels) :
    site.labels? f cs = some out → site.labels? g cs = some out := by
  cases site with
  | absent => exact id
  | fixed a =>
    apply bind_extends (extendsRead a)
    exact fun _ _ => id
  | dependent rays =>
    cases a : rayOrder? cs false rays <;> cases b : rayOrder? cs true rays <;>
      simp only [Site.labels?,a,b] <;> try exact id
    rename_i l r
    cases l <;> cases r <;> try exact id
    rename_i l r
    apply bind_extends (extendsRead l)
    intro h
    apply bind_extends (extendsRead r)
    exact fun _ _ => id

private theorem profile_extends {f g : Hands} (more : ∀ a b, f a = some b → g a = some b)
    (n sh de : Nat) (t : Tree) (out : ArmProfile) :
    profile? f n sh de t = some out → profile? g n sh de t = some out := by
  induction n generalizing sh de t out with
  | zero => exact id
  | succ n ih =>
    obtain ⟨site,kids⟩ := t
    simp only [profile?]
    apply bind_extends (mapM_extends kids.entries (fun (a,b,c) => ih a b c))
    intro cs
    apply bind_extends (labels_extend more cs site)
    exact fun _ _ => id

/-- A successful comparison using only a partial table of physical hands
holds for every geometry realizing those entries. This includes exact ties
and the first deciding rule at any depth of a branched or rejoining arm. -/
theorem compareHands_realized {d : Nat} {x y : Tree} {read : Hands} {k : Result} (g : Geometry)
    (realizes : ∀ a b, read a = some b → readback? g a = some b)
    (ok : compareHands? d x y read = some k) : compareTrees? d x y g = some k := by
  apply bind_extends (profile_extends realizes d 0 0 x) _ k ok
  intro _
  apply bind_extends (profile_extends realizes d 0 0 y)
  exact fun _ _ => id

/-- If reflection exchanges the two middle rays, its change of oriented
volume cancels that exchange. Both attachment readings are the same
lowercase hand, for every defined signed tetrahedron. -/
theorem dependent_middle_swap (g : Geometry) (cs : List ArmProfile) (rays : List Ray)
    (a b c d : Nat) (h : RS)
    (order : rayOrder? cs false rays = some (some [a,b,c,d]))
    (reflected : rayOrder? cs true rays = some (some [a,c,b,d]))
    (hand : readback? g [a,b,c,d] = some h) :
    (Site.dependent rays).labels? (readback? g) cs =
      some (some (.pseudoasymmetric (pseudoRSOfRS h),.pseudoasymmetric (pseudoRSOfRS h))) := by
  cases h <;> simp [Site.labels?,order,reflected,
    LocalizedMarkedTerminalGaugeSwap.readback_swap23,hand,RS.swap]

/-- Which written ligand wins, including Rule 4b's locally chosen references
and Rule 5's fixed references. An exact tie or unavailable hand has no winner. -/
def End.first? : End → Geometry → Option Bool
  | .ranked,_ => some true
  | .hands x y,g => do
    let a ← readback? g x
    let b ← readback? g y
    guard (a != b)
    return a == .R
  | .ordered x y,g => do
    let s::xs ← x.mapM (readback? g) | none
    let t::ys ← y.mapM (readback? g) | none
    orderedFirst? s t xs ys
  | .donors d x y,g => do
    let result ← compareTrees? d x y g
    guard (result.score != 0)
    return result.score > 0

/-- Endpoint priority on the structure and its reflection determines whether
its two ligands are enantiomorphic. Swapping priorities at both ends preserves
the senior-ray pairing. -/
def combine? (l r lm rm : Option Bool) (cis : Option Bool) : Option StereoOutcome := do
  let a ← l
  let b ← r
  let x ← lm
  let y ← rm
  RingMonoalkeneReport.Exocyclic.pairedOutcome? (a != x) (b != y)
    (some (some a)) (some (some b)) cis

theorem combine_reflection (l r lm rm c : Option Bool) :
    combine? lm rm l r c = (combine? l r lm rm c).map RingMonoalkeneReport.Exocyclic.reflectBondOutcome := by
  rcases l with _ | ⟨_ | _⟩ <;> rcases r with _ | ⟨_ | _⟩ <;>
    rcases lm with _ | ⟨_ | _⟩ <;> rcases rm with _ | ⟨_ | _⟩ <;>
    rcases c with _ | ⟨_ | _⟩ <;> rfl

/-- If both endpoints exchange senior ligands on reflection, ordinary E/Z
follows the parity of the two local choices and the physical side pairing. -/
theorem two_rule5 (a b c : Bool) :
    combine? (some a) (some b) (some (!a)) (some (!b)) (some c) =
      some (.alkene (if (a == b) == c then .Z else .E)) := by
  cases a <;> cases b <;> cases c <;> rfl

end TetraStereo.Engine.RingAlkeneDonors
assert_kernel_only TetraStereo.Engine.RingAlkeneDonors.compareHands_realized
assert_kernel_only TetraStereo.Engine.RingAlkeneDonors.compareTrees_first
assert_kernel_only TetraStereo.Engine.RingAlkeneDonors.dependent_middle_swap
assert_kernel_only TetraStereo.Engine.RingAlkeneDonors.combine_reflection
assert_kernel_only TetraStereo.Engine.RingAlkeneDonors.pairWord_complete
assert_kernel_only TetraStereo.Engine.RingAlkeneDonors.orderedFirst_tied
assert_kernel_only TetraStereo.Engine.RingAlkeneDonors.two_rule5
