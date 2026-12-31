import TetraStereo.Combinatorics.UniversalMolDirectionCycle
import TetraStereo.Combinatorics.UniversalMolDirectionLocal

/-!
# Sharp directional token cost with complementary carriers

Traverse an alternating cycle, taking the ring ligands as references.
Each shared single bond is written in the traversal direction. At each
of its endpoints the other ligand is a specified, independently writable
single bond oriented outward. Those other bonds are private to their
incidences. Only the number of directional marks is priced.

An odd number of Z readings forces at least one shared bond to carry
no mark. At that site the two complementary bonds must both be marked.
One such site anywhere suffices. The proof uses the end inference rule
for both the lower bound and the construction. The model does not assert
availability of these private carriers on an arbitrary molecular graph.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDirection.Cycle
open OneCenter

theorem tag_reading (x y : Bool) : tag x y = reading (!x) y := by
  cases x <;> cases y <;> rfl

/-- The incoming reference is the target of a directed single bond.
The outgoing reference is the source of the next one. -/
theorem raw_tag (i o : RawBond) (x y : Bool) (nonloop : i.source ≠ i.target)
    (hx : i.kind.directional? = some x) (hy : o.kind.directional? = some y) :
    (do return reading (← side i i.target) (← side o o.source)) = some (tag x y) := by
  simp [side,hx,hy,nonloop,tag_reading]

/-- Three candidate token positions at one shared single bond. -/
structure Ink where
  shared : Option Bool
  atSource : Option Bool
  atTarget : Option Bool

/-- `z` is the inferred outward side on the source end, and `y` the
inferred side at the target expressed along the traversal. -/
def Supplies (m : Ink) (z y : Bool) : Prop :=
  infer? m.shared m.atSource = some (some z) ∧
  infer? (m.shared.map (!·)) m.atTarget = some (some (!y))

def token (a b : ℕ) (x : Option Bool) : RawBond :=
  ⟨a,b,match x with | none => .single | some true => .up | some false => .down⟩

private theorem source_side (a b : ℕ) (x : Option Bool) : side (token a b x) a = x := by
  rcases x with _ | (_|_) <;> simp [token,side,ParsedBondKind.directional?]

private theorem target_side (a b : ℕ) (h : a ≠ b) (x : Option Bool) :
    side (token a b x) b = x.map (!·) := by
  rcases x with _ | (_|_) <;> simp [token,side,h,ParsedBondKind.directional?]

/-- Choose the private carriers `a-p` and `b-q` explicitly. Incidence,
carrier independence and legal valence belong to the supplying graph. -/
theorem supplies_raw (m : Ink) (z y : Bool) (a b p q : ℕ) (h : a ≠ b) :
    Supplies m z y ↔
      infer? (side (token a b m.shared) a) (side (token a p m.atSource) a) = some (some z) ∧
      infer? (side (token a b m.shared) b) (side (token b q m.atTarget) b) = some (some (!y)) := by
  rw [source_side,source_side,target_side a b h,source_side]
  rfl

theorem supplies_iff (m : Ink) (z y : Bool) :
    Supplies m z y ↔
    (m.shared = some z ∧ z = y ∧ (m.atSource = none ∨ m.atSource = some (!z)) ∧
      (m.atTarget = none ∨ m.atTarget = some y)) ∨
    (m.shared = none ∧ m.atSource = some (!z) ∧ m.atTarget = some y) := by
  rcases m with ⟨s,p,q⟩
  unfold Supplies
  revert s p q z y
  decide +kernel

def price (m : Ink) : ℕ :=
  m.shared.isSome.toNat + m.atSource.isSome.toNat + m.atTarget.isSome.toNat

def total : List Ink → ℕ
  | [] => 0
  | m :: ms => price m + total ms

def writeJoint (y c : Bool) : Ink :=
  if c then ⟨none,some y,some y⟩ else ⟨some y,none,none⟩

theorem writeJoint_spec (y c : Bool) :
    Supplies (writeJoint y c) (if c then !y else y) y ∧
      price (writeJoint y c) = 1 + (if c then 1 else 0) := by
  cases c <;> cases y <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem price_bound (m : Ink) (z y : Bool) (h : Supplies m z y) :
    1 + (if decide (z ≠ y) then 1 else 0) ≤ price m := by
  rcases (supplies_iff ..).mp h with ⟨s,rfl,_,_⟩ | ⟨s,p,q⟩
  · simp [price,s]
    omega
  · simp [price,s,p,q]
    split <;> omega

/-- `xs` lists incoming sides along the traversal. Each following joint
provides the present outgoing side and the next incoming side. `last`
supplies the closing side when no next entry is present. -/
def Along (last : Bool) : List Geometry → List Bool → List Ink → Prop
  | [], [], [] => True
  | g :: gs, x :: xs, m :: ms =>
      (∃ z, Supplies m z (xs.headD last) ∧ reading (!x) z = g) ∧ Along last gs xs ms
  | _, _, _ => False

def Writes (gs : List Geometry) (ms : List Ink) : Prop :=
  ∃ xs, Along (xs.headD false) gs xs ms

private theorem switch (y z : Bool) : (if decide (z ≠ y) then !y else y) = z := by
  cases y <;> cases z <;> rfl

private theorem extract (last : Bool) (gs : List Geometry) (xs : List Bool) (ms : List Ink)
    (h : Along last gs xs ms) :
    ∃ ws : List (Geometry × Bool), ws.map Prod.fst = gs ∧
      readFrom last xs = ws.map corrected ∧ gs.length + (ws.map Prod.snd).count true ≤ total ms := by
  induction gs generalizing xs ms with
  | nil =>
    cases xs <;> cases ms <;> try contradiction
    exact ⟨[],rfl,rfl,by simp [total]⟩
  | cons g gs ih =>
    cases xs with
    | nil => cases ms <;> contradiction
    | cons x xs =>
      cases ms with
      | nil => contradiction
      | cons m ms =>
        obtain ⟨⟨z,hz,e⟩,t⟩ := h
        obtain ⟨ws,a,b,d⟩ := ih xs ms t
        let c := decide (z ≠ xs.headD last)
        refine ⟨(g,c) :: ws,by simp [a],?_,?_⟩
        · simp only [readFrom,List.map_cons,b,List.cons.injEq,and_true]
          apply (cut_local ..).mp
          rw [tag_reading,show (if c then !(xs.headD last) else xs.headD last) = z from switch ..,e]
        · have p := price_bound m z _ hz
          simp only [List.length_cons,List.map_cons,List.count_cons,beq_iff_eq,total,c]
          omega

private def writeFrom (last : Bool) : List (Geometry × Bool) → List Bool → List Ink
  | (_,c) :: ws, _ :: xs => writeJoint (xs.headD last) c :: writeFrom last ws xs
  | _, _ => []

private theorem construct (last : Bool) (ws : List (Geometry × Bool)) (xs : List Bool)
    (h : readFrom last xs = ws.map corrected) :
    let ms := writeFrom last ws xs
    Along last (ws.map Prod.fst) xs ms ∧
      total ms = ws.length + (ws.map Prod.snd).count true ∧
      ms.map (fun m => m.shared.isNone) = ws.map Prod.snd := by
  induction ws generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨trivial,rfl,rfl⟩
    | cons => contradiction
  | cons w ws ih =>
    rcases w with ⟨g,c⟩
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [readFrom,List.map_cons,List.cons.injEq] at h
      obtain ⟨a,b,d⟩ := ih xs h.2
      have p := writeJoint_spec (xs.headD last) c
      refine ⟨⟨⟨_,p.1,?_⟩,a⟩,?_,?_⟩
      · rw [← tag_reading]
        exact (cut_local ..).mpr h.1
      · simp only [writeFrom,total,b,p.2,List.length_cons,List.map_cons,List.count_cons,beq_iff_eq]
        omega
      · simp only [writeFrom,List.map_cons,d]
        cases c <;> rfl

/-- Encode a requested set of unmarked shared bonds, starting with the
incoming side false. A true flag selects the two specified private carriers. -/
def plan (ws : List (Geometry × Bool)) : List Ink :=
  let xs := emit (ws.map corrected) false
  writeFrom (xs.headD false) ws xs

theorem realize_cuts (ws : List (Geometry × Bool))
    (h : (ws.map Prod.snd).count true % 2 = (ws.map Prod.fst).count .Z % 2) :
    Writes (ws.map Prod.fst) (plan ws) ∧
    total (plan ws) = ws.length + (ws.map Prod.snd).count true ∧
    (plan ws).map (fun m => m.shared.isNone) = ws.map Prod.snd := by
  let xs := emit (ws.map corrected) false
  have hx : Spells (ws.map corrected) xs :=
    (spells_iff ..).mpr ⟨(exists_iff ..).mp ((cut_iff ws).mpr h),.inl rfl⟩
  obtain ⟨a,b⟩ := construct (xs.headD false) ws xs hx
  exact ⟨⟨xs,a⟩,b⟩

def schedule (gs : List Geometry) : List (Geometry × Bool) :=
  match gs with
  | [] => []
  | g :: rest => (g,decide (gs.count .Z % 2 = 1)) :: rest.map fun t => (t,false)

def encode (gs : List Geometry) : List Ink := plan (schedule gs)

theorem encode_spec (gs : List Geometry) :
    Writes gs (encode gs) ∧ total (encode gs) = gs.length + gs.count .Z % 2 := by
  have tags : (schedule gs).map Prod.fst = gs := by
    cases gs <;> simp [schedule,Function.comp_def]
  have count : ((schedule gs).map Prod.snd).count true = gs.count .Z % 2 := by
    cases gs with
    | nil => rfl
    | cons g rest =>
      simp only [schedule,List.map_cons,List.count_cons,beq_iff_eq,decide_eq_true_eq]
      simp [Function.comp_def,List.map_const',List.count_replicate]
      split_ifs <;> omega
  obtain ⟨a,b,_⟩ := realize_cuts (schedule gs) (by rw [tags,count,Nat.mod_mod])
  rw [tags] at a
  exact ⟨a,by rw [encode,b,count]; congr 1; simpa using congrArg List.length tags⟩

theorem minimum_tokens (gs : List Geometry) :
    IsLeast {k | ∃ ms, Writes gs ms ∧ total ms = k} (gs.length + gs.count .Z % 2) := by
  constructor
  · exact ⟨encode gs,encode_spec gs⟩
  rintro k ⟨ms,⟨xs,h⟩,rfl⟩
  obtain ⟨ws,t,e,b⟩ := extract _ _ _ _ h
  have c : Cost gs ((ws.map Prod.snd).count true) := ⟨ws,t,rfl,xs,e⟩
  exact (Nat.add_le_add_left ((min_cost gs).2 c) _).trans b

assert_kernel_only tag_reading
assert_kernel_only raw_tag
assert_kernel_only supplies_raw
assert_kernel_only supplies_iff
assert_kernel_only writeJoint_spec
assert_kernel_only price_bound
assert_kernel_only realize_cuts
assert_kernel_only encode_spec
assert_kernel_only minimum_tokens

end TetraStereo.Combinatorics.UniversalStereo.MolDirection.Cycle
