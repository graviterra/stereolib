import TetraStereo.Combinatorics.UniversalMolDirectionLocal

/-!
# Compiling written directions on shared bonds

Every token must participate in a two-sided reading. If a shared mark
touches another axis that has no mark at its far end, the latter gets
no descriptor. Check the local carrier lists even in that case.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDirection
open OneCenter HexagonStrip MolQuery Universal.Twist

def incident (e : RawBond) (a : ℕ) := e.source == a || e.target == a

def wing (e : RawBond) (a b : ℕ) := incident e a && !incident e b

def near (e d : RawBond) := wing e d.source d.target || wing e d.target d.source

def touchedOn (ms ds : List RawBond) := ds.filter fun d => ms.any fun e => near e d

def completeOn (ms ds : List RawBond) := ds.filter fun d =>
  (ms.any fun e => wing e d.source d.target) && (ms.any fun e => wing e d.target d.source)

def accounted (ms ds : List RawBond) :=
  let full := completeOn ms ds
  ms.all fun e => full.any fun d => near e d

def touched (m : RawMolecule) := touchedOn (markers m) (axes m)

def Covered (m : RawMolecule) : Prop :=
  ∀ e ∈ markers m, ∃ d ∈ axes m, near e d = true ∧
    (∃ l ∈ markers m, wing l d.source d.target = true) ∧
    (∃ r ∈ markers m, wing r d.target d.source = true)

theorem accounted_iff (m : RawMolecule) :
    accounted (markers m) (axes m) = true ↔ Covered m := by
  simp only [Covered,accounted,completeOn,List.all_eq_true,List.any_eq_true,
    List.mem_filter,Bool.and_eq_true]
  grind

theorem covered_expanded (m : RawMolecule) : Covered m.withExplicitHydrogens ↔ Covered m := by
  rw [← accounted_iff,← accounted_iff,markers_expanded,axes_expanded]

theorem touched_expanded (m : RawMolecule) : touched m.withExplicitHydrogens = touched m := by
  simp only [touched,markers_expanded,axes_expanded]

variable {n : ℕ}

def triple (a b : End n) (g : Geometry) : List (Constraint (Fin n)) :=
  [.alkene a.fst a.root b.root b.fst g,
   .alkene a.fst a.root b.root b.snd (opposite g),
   .alkene a.snd a.root b.root b.fst (opposite g)]

def emitRows (a b : End n) : List (Constraint (Fin n)) :=
  match a.up, b.up with
  | some x, some y => triple a b (reading x y)
  | _, _ => []

def Matches (p : Fin n → V) (a b : End n) : Prop :=
  ∀ x y, a.up = some x → b.up = some y →
    Four (reading x y) (p b.root-p a.root)
      (p a.fst-p a.root) (p a.snd-p a.root) (p b.fst-p b.root) (p b.snd-p b.root)

theorem three_iff (g : Geometry) (v l s r t : V) :
    Alkene g v l r ∧ Alkene (opposite g) v l t ∧ Alkene (opposite g) v s r ↔
      Four g v l s r t := by
  rw [four_iff]
  exact and_congr_right fun h => by rw [change_right h,change_left h,and_comm]

theorem emit_iff (p : Fin n → V) (a b : End n) :
    (∀ c ∈ emitRows a b, c.Holds p) ↔ Matches p a b := by
  cases ha : a.up <;> cases hb : b.up <;>
    simp [emitRows,Matches,ha,hb,triple,Constraint.Holds,three_iff]

theorem emit_length (a b : End n) : (emitRows a b).length ≤ 3 := by
  unfold emitRows
  split <;> simp [triple]

variable (m : RawMolecule)
def axis? (d : RawBond) : Option (Rows m) := do
  let a ← end? m.atomCount d.source (arms m d.source d.target)
  let b ← end? m.atomCount d.target (arms m d.target d.source)
  return emitRows a b

def Valid (d : RawBond) (a b : End m.atomCount) : Prop :=
  a.Valid d.source (arms m d.source d.target) ∧ b.Valid d.target (arms m d.target d.source)

def collect : List RawBond → Option (Rows m)
  | [] => some []
  | d :: ds => do
    let cs ← axis? m d
    let rest ← collect ds
    return cs ++ rest

def compile? : Option (Rows m) :=
  let ms := markers m
  let ds := axes m
  if accounted ms ds then collect m (touchedOn ms ds) else none

def Directional (P : End m.atomCount → End m.atomCount → Prop) : Prop :=
  Covered m ∧ ∀ d ∈ touched m, ∃ a b, Valid m d a b ∧ P a b

def Admitted := Directional m (fun _ _ => True)
def Directions (p : PointMap m) := Directional m (Matches p)

def Every (P : Constraint (Fin m.atomCount) → Prop) (cs : Option (Rows m)) :=
  ∃ rs, cs = some rs ∧ ∀ c ∈ rs, P c

variable (P : Constraint (Fin m.atomCount) → Prop)
theorem axis_spec (d : RawBond) : Every m P (axis? m d) ↔
    ∃ a b, Valid m d a b ∧ ∀ c ∈ emitRows a b, P c := by
  simp only [axis?,Every,Valid,← end_iff]
  cases end? m.atomCount d.source (arms m d.source d.target) <;>
    cases end? m.atomCount d.target (arms m d.target d.source) <;> simp

theorem collect_spec (ds : List RawBond) :
    Every m P (collect m ds) ↔ ∀ d ∈ ds, Every m P (axis? m d) := by
  induction ds with
  | nil => simp [Every,collect]
  | cons d ds ih =>
    rw [List.forall_mem_cons,← ih,collect]
    cases axis? m d <;> cases collect m ds <;> simp [Every,or_imp,forall_and]

theorem compile_spec : Every m P (compile? m) ↔
    Directional m (fun a b => ∀ c ∈ emitRows a b, P c) := by
  unfold compile?
  dsimp only
  split
  · next h => simp only [Directional,(accounted_iff m).mp h,true_and,touched,
      collect_spec,axis_spec]
  · next h => simp [Directional,← accounted_iff,h,Every]

theorem admitted_iff : (compile? m).isSome = true ↔ Admitted m := by
  simpa [Every,Admitted,Option.isSome_iff_exists] using compile_spec m (fun _ => True)

theorem directions_iff (p : PointMap m) :
    Every m (fun c => c.Holds p) (compile? m) ↔ Directions m p := by
  simp only [compile_spec,emit_iff,Directions]

theorem plain_compile (h : plain m = true) : compile? m = some [] := by
  have e : markers m = [] := by
    rw [markers,List.filter_eq_nil_iff]
    intro a ha
    have t := List.all_eq_true.mp h a ha
    cases y : a.kind.directional? <;> simp_all
  simp [compile?,e,accounted,touchedOn,collect]

assert_kernel_only accounted_iff
assert_kernel_only covered_expanded
assert_kernel_only touched_expanded
assert_kernel_only three_iff
assert_kernel_only emit_iff
assert_kernel_only emit_length
assert_kernel_only axis_spec
assert_kernel_only collect_spec
assert_kernel_only compile_spec
assert_kernel_only admitted_iff
assert_kernel_only directions_iff
assert_kernel_only plain_compile

end TetraStereo.Combinatorics.UniversalStereo.MolDirection
