import TetraStereo.Engine.RingRelativeDonor
import TetraStereo.Engine.RingDonorRoutes

/-! Relative configurations at ordered tetrahedral donors after a Rule 3 tie.
The molecular planner must first establish the order of the occurrences. -/
namespace TetraStereo.Engine.RingRelativeOrdered
open OneCenter RingRelativeDonor

/-- A sign relative to a fixed order of four physical ligand positions. -/
structure Lit (α : Type*) where
  key : α
  flip : Bool

def Lit.bit (h : α → Bool) (x : Lit α) := h x.key ^^ x.flip

def edge (x y : Lit α) (d : Bool) : Relation α :=
  ⟨x.key,y.key,d ^^ x.flip ^^ y.flip⟩

private theorem edge_iff (h : α → Bool) (x y : Lit α) (d : Bool) :
    Satisfies h (edge x y d) ↔ (x.bit h ^^ y.bit h) = d := by
  change ((h x.key ^^ h y.key) = (d ^^ x.flip ^^ y.flip)) ↔
    (((h x.key ^^ x.flip) ^^ (h y.key ^^ y.flip)) = d)
  generalize h x.key = a; generalize h y.key = b
  cases a <;> cases b <;> cases x.flip <;> cases y.flip <;> cases d <;> decide

abbrev Selection := Option (Bool × Bool)

structure Branch (α : Type*) where
  constraints : List (Relation α)
  selection : Selection

def Models (h : α → Bool) (es : List (Relation α)) := ∀ e ∈ es, Satisfies h e

def Admits (h : α → Bool) (cs : List (Branch α)) (s : Selection) : Prop :=
  ∃ c ∈ cs, Models h c.constraints ∧ c.selection = s

private def assuming (e : Relation α) (cs : List (Branch α)) :=
  cs.map fun c => {c with constraints := e :: c.constraints}

private theorem assumes (h : α → Bool) (e : Relation α) (cs : List (Branch α)) (s : Selection) :
    Admits h (assuming e cs) s ↔ Satisfies h e ∧ Admits h cs s := by
  simp [Admits,assuming,Models]
  grind

private theorem either (h : α → Bool) (cs ds : List (Branch α)) (s : Selection) :
    Admits h (cs ++ ds) s ↔ Admits h cs s ∨ Admits h ds s := by
  simp only [Admits,List.mem_append]
  grind

private def fixed (v : Bool) : Selection := some (v,v)
private def varying (v : Bool) : Selection := some (v,!v)

private def finish (anchor left : Lit α) (d : Bool) : List (Branch α) :=
  if d then [⟨[edge left anchor true],varying true⟩,⟨[edge left anchor false],varying false⟩]
  else [⟨[],none⟩]

private def tailCases (anchor l r : Lit α) (d : Bool) :
    List (Lit α × Lit α) → List (Branch α)
  | [] => finish anchor l d
  | (a,b)::rest =>
    [⟨[edge l a false,edge r b true],fixed true⟩,
     ⟨[edge l a true,edge r b false],fixed false⟩] ++
    assuming (edge a b d) (tailCases anchor l r d rest)

/-- Fix the relation of the first two occurrences. Then each tied position
adds just one binary relation, even when the donors are in different groups. -/
def ordered (anchor l r : Lit α) (pairs : List (Lit α × Lit α)) :=
  assuming (edge l r false) (tailCases anchor l r false pairs) ++
  assuming (edge l r true) (tailCases anchor l r true pairs)

/-- Direct lexicographic comparison for a single assignment. The first
component of a selection is its winner; the second is the reflected winner. -/
def choose (anchor l r : Bool) : List (Bool × Bool) → Selection
  | [] => if l == r then none else varying (l != anchor)
  | (x,y)::xs => if (l == x) == (r == y) then choose anchor l r xs else fixed (l == x)

private theorem finish_exact (h : α → Bool) (anchor l r : Lit α) (d : Bool) (v : Selection)
    (rel : (l.bit h ^^ r.bit h) = d) :
    Admits h (finish anchor l d) v ↔ choose (anchor.bit h) (l.bit h) (r.bit h) [] = v := by
  simp only [Admits,finish,Models,choose]
  cases hd : d <;> cases ha : anchor.bit h <;> cases hl : l.bit h <;> cases hr : r.bit h <;>
    simp_all [edge_iff]

private def bits (h : α → Bool) (pairs : List (Lit α × Lit α)) :=
  pairs.map fun (a,b) => (a.bit h,b.bit h)

private theorem tail_exact (h : α → Bool) (anchor l r : Lit α) (d : Bool) (v : Selection)
    (rel : (l.bit h ^^ r.bit h) = d) (pairs : List (Lit α × Lit α)) :
    Admits h (tailCases anchor l r d pairs) v ↔
      choose (anchor.bit h) (l.bit h) (r.bit h) (bits h pairs) = v := by
  induction pairs with
  | nil => exact finish_exact h anchor l r d v rel
  | cons pair rest ih =>
    obtain ⟨a,b⟩ := pair
    simp only [tailCases,either,assumes,ih,bits,List.map_cons,choose]
    simp [Admits,Models,edge_iff]
    cases hl : l.bit h <;> cases hr : r.bit h <;> cases ha : a.bit h <;> cases hb : b.bit h <;>
      simp_all [bits]

theorem ordered_exact (h : α → Bool) (anchor l r : Lit α) (pairs : List (Lit α × Lit α)) (s : Selection) :
    Admits h (ordered anchor l r pairs) s ↔ choose (anchor.bit h) (l.bit h) (r.bit h) (bits h pairs) = s := by
  simp only [ordered,either,assumes,edge_iff]
  cases hd : l.bit h ^^ r.bit h <;> simp [tail_exact _ _ _ _ _ _ hd]

def hand (anchor bit : Bool) : RS := if bit != anchor then .R else .S

private def actual (anchor l r : Bool) (pairs : List (Bool × Bool)) :=
  RingAlkeneDonors.orderedFirst? (hand anchor l) (hand anchor r)
    (pairs.map fun p => hand anchor p.1) (pairs.map fun p => hand anchor p.2)

/-- This binary recurrence computes the existing Rule 4b/5 comparison
both on the specified hands and with every hand reflected. -/
theorem choose_production (a l r : Bool) (pairs : List (Bool × Bool)) :
    (choose a l r pairs).map Prod.fst = actual a l r pairs ∧
    (choose a l r pairs).map Prod.snd = actual (!a) l r pairs := by
  induction pairs with
  | nil => cases a <;> cases l <;> cases r <;> decide
  | cons pair rest ih =>
    obtain ⟨x,y⟩ := pair
    cases a <;> cases l <;> cases r <;> cases x <;> cases y <;>
      first | exact ih | exact ⟨rfl,rfl⟩

/-- For arbitrary chain length, the alternatives grow linearly. -/
theorem ordered_length (anchor l r : Lit α) (pairs : List (Lit α × Lit α)) :
    (ordered anchor l r pairs).length = 4*pairs.length+3 := by
  have n (d : Bool) : (tailCases anchor l r d pairs).length = 2*pairs.length+(if d then 2 else 1) := by
    induction pairs with
    | nil => cases d <;> rfl
    | cons pair rest ih => cases pair; simp [tailCases,assuming,ih]; omega
  simp [ordered,assuming,n]; omega

def combine (cis : Bool) : Selection → Selection → Option BlueBookP91.Descriptor
  | some a,some b => some (RingDonorRoutes.planar cis a b)
  | _,_ => none

/-- Retain witnesses jointly across the two ends. An empty list denotes an
inconsistent specification. A list containing none admits a tied comparison. -/
def outcomes [DecidableEq α] (es : List (Relation α)) (ls rs : List (Branch α)) (cis : Bool) :=
  (ls.flatMap fun l => rs.filterMap fun r =>
    if (compile (es ++ l.constraints ++ r.constraints)).isSome then some (combine cis l.selection r.selection)
    else none).dedup

private theorem feasible [DecidableEq α] (es : List (Relation α)) :
    (compile es).isSome = true ↔ ∃ h, Models h es := by
  constructor
  · intro ok
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,(compile_exact es _).mp ⟨t,ht,(fun _ => false),fun _ => rfl⟩⟩
  · rintro ⟨h,sat⟩
    obtain ⟨t,ht,_⟩ := (compile_exact es h).mpr sat
    simp [ht]

theorem outcomes_exact [DecidableEq α] (es : List (Relation α)) (ls rs : List (Branch α)) (cis : Bool)
    (v : Option BlueBookP91.Descriptor) :
    v ∈ outcomes es ls rs cis ↔
      ∃ h a b, Models h es ∧ Admits h ls a ∧ Admits h rs b ∧ combine cis a b = v := by
  simp only [outcomes,List.mem_dedup,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨l,hl,r,hr,eq⟩
    split at eq
    next ok =>
      obtain ⟨h,sat⟩ := (feasible _).mp ok
      simp only [Models,List.forall_mem_append] at sat
      exact ⟨h,_,_,sat.1.1,⟨l,hl,sat.1.2,rfl⟩,⟨r,hr,sat.2,rfl⟩,Option.some.inj eq⟩
    next => contradiction
  · rintro ⟨h,a,b,he,⟨l,hl,lh,rfl⟩,⟨r,hr,rh,rfl⟩,rfl⟩
    have ok := (feasible (es ++ l.constraints ++ r.constraints)).mpr
      ⟨h,by simpa only [Models,List.forall_mem_append] using And.intro (And.intro he lh) rh⟩
    exact ⟨l,hl,r,hr,by rw [if_pos ok]⟩

/-- Keys use a common ligand order for all visits to the same donor. The
anchor denotes the reference against which true is the R hand. -/
abbrev Key := Option Rays
def anchor : Lit Key := ⟨none,false⟩

private inductive Swap where | ab | cd | ac | bd | bc

private def sortStep (s : Rays × Bool) (which : Swap) : Rays × Bool :=
  let ⟨r,sign⟩ := s
  match which with
  | .ab => if r.a ≤ r.b then s else (⟨r.b,r.a,r.c,r.d⟩,!sign)
  | .cd => if r.c ≤ r.d then s else (⟨r.a,r.b,r.d,r.c⟩,!sign)
  | .ac => if r.a ≤ r.c then s else (⟨r.c,r.b,r.a,r.d⟩,!sign)
  | .bd => if r.b ≤ r.d then s else (⟨r.a,r.d,r.c,r.b⟩,!sign)
  | .bc => if r.b ≤ r.c then s else (⟨r.a,r.c,r.b,r.d⟩,!sign)

private def stages := [Swap.ab,.cd,.ac,.bd,.bc]

def token (r : Rays) : Lit Key :=
  let (v,f) := stages.foldl sortStep (r,false)
  ⟨some v,f⟩

private def observed (g : LocalizedGenericMarkedRecalculation.Geometry) (s : Rays × Bool) :=
  (LocalizedGenericMarkedRecalculation.readback? g s.1.order).map fun h => (h == .R) ^^ s.2

private theorem flipped (h : Option RS) (f : Bool) :
    (h.map RS.swap).map (fun s => (s == .R) ^^ !f) = h.map (fun s => (s == .R) ^^ f) := by
  cases h with | none => rfl | some v => cases v <;> cases f <;> rfl

private theorem sort_preserves (g : LocalizedGenericMarkedRecalculation.Geometry) (s : Rays × Bool) (w : Swap) :
    observed g (sortStep s w) = observed g s := by
  obtain ⟨⟨a,b,c,d⟩,f⟩ := s
  cases w <;> dsimp only [sortStep] <;> split <;> first | rfl | dsimp only [observed,Rays.order]
  · rw [LocalizedMarkedTerminalGaugeSwap.readback_swap12 g a b c d,flipped]
  · rw [LocalizedMarkedTerminalGaugeSwap.readback_swap34 g a b c d,flipped]
  · rw [LocalizedMarkedTerminalGaugeSwap.readback_swap13 g a b c d,flipped]
  · rw [LocalizedMarkedTerminalGaugeSwap.readback_swap24 g a b c d,flipped]
  · rw [LocalizedMarkedTerminalGaugeSwap.readback_swap23 g a b c d,flipped]

theorem token_geometry (r : Rays) (g : LocalizedGenericMarkedRecalculation.Geometry) :
    observed g (stages.foldl sortStep (r,false)) =
      (LocalizedGenericMarkedRecalculation.readback? g r.order).map (· == .R) := by
  simp only [stages,List.foldl_cons,List.foldl_nil,sort_preserves]
  simp [observed]

private def ray? : List Nat → Option Rays
  | [a,b,c,d] => if ([a,b,c,d] : List Nat).Nodup then some ⟨a,b,c,d⟩ else none
  | _ => none

inductive End where
  | ranked
  | hands (l r : Rays)
  | ordered (l r : Rays) (pairs : List (Rays × Rays))

def End.raw : End → RingAlkeneDonors.End
  | .ranked => .ranked
  | .hands l r => .hands l.order r.order
  | .ordered l r ps => .ordered (l.order :: ps.map (fun p => p.1.order))
      (r.order :: ps.map (fun p => p.2.order))

private def extract? : RingAlkeneDonors.End → Option End
  | .ranked => some .ranked
  | .hands x y => return .hands (← ray? x) (← ray? y)
  | .ordered x y => do
    let l::ls ← x.mapM ray? | none
    let r::rs ← y.mapM ray? | none
    guard (ls.length == rs.length)
    return .ordered l r (ls.zip rs)
  | .donors .. => none

def compileEnd? (raw : RingAlkeneDonors.End) : Option End := do
  let e ← extract? raw
  guard (e.raw == raw)
  return e

theorem compileEnd_sound {raw e} (ok : compileEnd? raw = some e) : e.raw = raw := by
  cases he : extract? raw with
  | none => simp [compileEnd?,he] at ok
  | some v => by_cases same : v.raw = raw <;> simp_all [compileEnd?]

private def tokens (ps : List (Rays × Rays)) := ps.map fun (x,y) => (token x,token y)

def End.paths : End → List (Branch Key)
  | .ranked => [⟨[],fixed true⟩]
  | .hands l r => RingRelativeOrdered.ordered anchor (token l) (token r) []
  | .ordered l r ps => RingRelativeOrdered.ordered anchor (token l) (token r) (tokens ps)

def End.pick (h : Key → Bool) : End → Selection
  | .ranked => fixed true
  | .hands l r => choose (anchor.bit h) ((token l).bit h) ((token r).bit h) []
  | .ordered l r ps => choose (anchor.bit h) ((token l).bit h) ((token r).bit h) (bits h (tokens ps))

theorem end_exact (h : Key → Bool) (e : End) (s : Selection) :
    Admits h e.paths s ↔ e.pick h = s := by
  cases e with
  | ranked => simp [End.paths,End.pick,Admits,Models]
  | hands l r => exact ordered_exact h anchor _ _ [] s
  | ordered l r ps => exact ordered_exact h anchor _ _ _ s

open LocalizedGenericMarkedRecalculation (Geometry readback? mirror)

def End.rays : End → List Rays
  | .ranked => []
  | .hands x y => [x,y]
  | .ordered x y ps => x :: y :: ps.map Prod.fst ++ ps.map Prod.snd

private def signed (h : Key → Bool) (r : Rays) := hand (anchor.bit h) ((token r).bit h)

def End.Realized (e : End) (g : Geometry) (h : Key → Bool) :=
  ∀ r ∈ e.rays, readback? g r.order = some (signed h r)

private theorem read_many (f : α → β) (measure : β → Option γ) (v : α → γ) (xs : List α)
    (ok : ∀ x ∈ xs, measure (f x) = some (v x)) :
    (xs.map f).mapM measure = some (xs.map v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [ok x (by simp),ih (fun y hy => ok y (by simp [hy]))]

private theorem ordered_read (l r : Rays) (ps : List (Rays × Rays)) (g : Geometry)
    (f : Rays → RS) (ok : ∀ t ∈ (End.ordered l r ps).rays, readback? g t.order = some (f t)) :
    (End.ordered l r ps).raw.first? g = RingAlkeneDonors.orderedFirst? (f l) (f r)
      (ps.map fun p => f p.1) (ps.map fun p => f p.2) := by
  have left := read_many (fun p : Rays × Rays => p.1.order) (readback? g) (fun p => f p.1) ps
    (fun x hx => ok _ (by simp [End.rays,List.mem_map_of_mem (f := Prod.fst) hx]))
  have right := read_many (fun p : Rays × Rays => p.2.order) (readback? g) (fun p => f p.2) ps
    (fun x hx => ok _ (by simp [End.rays,List.mem_map_of_mem (f := Prod.snd) hx]))
  simp [End.raw,RingAlkeneDonors.End.first?,ok l (by simp [End.rays]),ok r (by simp [End.rays]),left,right]

private theorem opposite (a b : Bool) : (hand a b).swap = hand (!a) b := by
  cases a <;> cases b <;> rfl

/-- A model realizing the physical frames computes the existing priority
at both the original geometry and its reflection, including an exact tie. -/
theorem end_geometry (e : End) (h : Key → Bool) (g : Geometry) (ok : e.Realized g h) :
    (e.pick h).map Prod.fst = e.raw.first? g ∧
    (e.pick h).map Prod.snd = e.raw.first? (mirror g) := by
  cases e with
  | ranked => exact ⟨rfl,rfl⟩
  | hands l r =>
    have hl := ok l (by simp [End.rays])
    have hr := ok r (by simp [End.rays])
    simp only [End.pick,End.raw,RingAlkeneDonors.End.first?,LocalizedGenericMarkedRecalculation.readback_mirror,
      hl,hr,signed,choose,Option.map_some]
    cases anchor.bit h <;> cases (token l).bit h <;> cases (token r).bit h <;> exact ⟨rfl,rfl⟩
  | ordered l r ps =>
    have rev (t) (mem : t ∈ (End.ordered l r ps).rays) :
        readback? (mirror g) t.order = some (hand (!(anchor.bit h)) ((token t).bit h)) := by
      simp [LocalizedGenericMarkedRecalculation.readback_mirror,ok t mem,signed,opposite]
    rw [ordered_read _ _ _ _ _ ok,ordered_read _ _ _ _ _ rev]
    simpa [End.pick,actual,bits,tokens,signed,Function.comp_def] using
      choose_production (anchor.bit h) ((token l).bit h) ((token r).bit h) (bits h (tokens ps))

structure Plan where
  cis : Bool
  left : End
  right : End

def Plan.labels (p : Plan) (es : List (Relation Key)) := outcomes es p.left.paths p.right.paths p.cis

theorem plan_exact (p : Plan) (es : List (Relation Key)) (v : Option BlueBookP91.Descriptor) :
    v ∈ p.labels es ↔ ∃ h, Models h es ∧ combine p.cis (p.left.pick h) (p.right.pick h) = v := by
  simp only [Plan.labels,outcomes_exact,end_exact]
  grind

open private RingAlkeneAuxiliary.Frame.expand from TetraStereo.Engine.RingAlkeneAuxiliary

def prepare? (m : RawMolecule) (rs : RingAlkeneAuxiliary.Readings) (i j : Nat) : Option Plan := do
  let .coupled f l r ← RingAlkeneAuxiliary.bondPlan? m rs i j | none
  let cis ← ((rs.flatMap fun (t,v) => RingAlkeneAuxiliary.Frame.expand t v).lookup f).join
  return ⟨cis,← compileEnd? l,← compileEnd? r⟩

def fromSpecification? (m : RawMolecule) (rs : RingAlkeneAuxiliary.Readings) (i j : Nat)
    (es : List (Relation Key)) := do
  return (← prepare? m rs i j).labels es

end TetraStereo.Engine.RingRelativeOrdered
assert_kernel_only TetraStereo.Engine.RingRelativeOrdered.ordered_exact
assert_kernel_only TetraStereo.Engine.RingRelativeOrdered.outcomes_exact
assert_kernel_only TetraStereo.Engine.RingRelativeOrdered.choose_production
assert_kernel_only TetraStereo.Engine.RingRelativeOrdered.plan_exact
assert_kernel_only TetraStereo.Engine.RingRelativeOrdered.end_geometry
assert_kernel_only TetraStereo.Engine.RingRelativeOrdered.token_geometry
