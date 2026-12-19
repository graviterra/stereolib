import TetraStereo.Combinatorics.UniversalMolValenceAxisEmit

/-!
# Directions with one-arm nitrogen endpoints on a shared graph

Every directional bond must belong to at least one fully marked axis.
A mark shared with an incompletely marked axis still requires the latter
to have legal wing lists. All checks refer to one point map on the
expanded molecule. On every previously admitted input the emitted rows,
including their order, are identical to the original directional rows.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis
open HexagonStrip OneCenter Universal.Twist MolDirection
open MolQuery (PointMap Rows)

variable (m : RawMolecule)

def Endpoints (d : RawBond) (a b : Wing m.atomCount) : Prop :=
  IsWing m d.source (arms m d.source d.target) a ∧
  IsWing m d.target (arms m d.target d.source) b

def Conditions (P : Wing m.atomCount → Wing m.atomCount → Prop) : Prop :=
  Covered m ∧ ∀ d ∈ touched m, ∃ a b, Endpoints m d a b ∧ P a b

def Supported : Prop := Conditions m fun _ _ => True

def Holds (p : PointMap m) : Prop := Conditions m (Bears p)

def inspectAxis? (d : RawBond) : Option (Rows m) := do
  let a ← wing? m d.source (arms m d.source d.target)
  let b ← wing? m d.target (arms m d.target d.source)
  return emit a b

def collectAxes : List RawBond → Option (Rows m)
  | [] => some []
  | d :: ds => do
    let cs ← inspectAxis? m d
    let rest ← collectAxes ds
    return cs ++ rest

def compile? : Option (Rows m) :=
  let ms := markers m
  let ds := axes m
  if accounted ms ds then collectAxes m (touchedOn ms ds) else none

variable (P : Constraint (Fin m.atomCount) → Prop)

theorem inspect_spec (d : RawBond) : Every m P (inspectAxis? m d) ↔
    ∃ a b, Endpoints m d a b ∧ ∀ c ∈ emit a b, P c := by
  simp only [inspectAxis?,Every,Endpoints,← wing_iff]
  cases wing? m d.source (arms m d.source d.target) <;>
    cases wing? m d.target (arms m d.target d.source) <;> simp

theorem collect_axes_spec (ds : List RawBond) :
    Every m P (collectAxes m ds) ↔ ∀ d ∈ ds, Every m P (inspectAxis? m d) := by
  induction ds with
  | nil => simp [Every,collectAxes]
  | cons d ds ih =>
    rw [List.forall_mem_cons,← ih,collectAxes]
    cases inspectAxis? m d <;> cases collectAxes m ds <;> simp [Every,or_imp,forall_and]

theorem compilation : Every m P (compile? m) ↔
    Conditions m (fun a b => ∀ c ∈ emit a b, P c) := by
  unfold compile?
  dsimp only
  split
  · next h => simp only [Conditions,(accounted_iff m).mp h,true_and,touched,
      collect_axes_spec,inspect_spec]
  · next h => simp [Conditions,← accounted_iff,h,Every]

theorem supported_iff : (compile? m).isSome = true ↔ Supported m := by
  simpa [Every,Supported,Option.isSome_iff_exists] using compilation m (fun _ => True)

theorem compile_iff (p : PointMap m) :
    (∃ cs, compile? m = some cs ∧ ∀ c ∈ cs, c.Holds p) ↔ Holds m p := by
  change Every m (fun c => c.Holds p) _ ↔ _
  simp only [compilation,emit_spec,Holds]

theorem inspect_old {d : RawBond} {a b : End m.atomCount} (v : Valid m d a b) :
    inspectAxis? m d = axis? m d := by
  simp only [inspectAxis?,axis?,wing_old m v.1,wing_old m v.2,
    (end_iff ..).mpr v.1,(end_iff ..).mpr v.2]
  exact congrArg some (emit_old a b)

theorem conservative (h : Admitted m) : compile? m = MolDirection.compile? m := by
  have same (ds : List RawBond) (sub : ∀ d ∈ ds, d ∈ touched m) :
      collectAxes m ds = collect m ds := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      obtain ⟨a,b,v,_⟩ := h.2 d (sub d List.mem_cons_self)
      rw [collectAxes,collect,inspect_old m v,ih (fun e he => sub e (List.mem_cons_of_mem _ he))]
  simp only [compile?,MolDirection.compile?,
    same (touchedOn (markers m) (axes m)) (fun _ he => he)]

theorem supports_old (h : Admitted m) : Supported m := by
  rw [← supported_iff,conservative m h,admitted_iff]
  exact h

theorem holds_old (h : Admitted m) (p : PointMap m) :
    Holds m p ↔ Directions m p := by
  rw [← compile_iff,conservative m h]
  exact directions_iff m p

assert_kernel_only inspect_spec
assert_kernel_only collect_axes_spec
assert_kernel_only compilation
assert_kernel_only supported_iff
assert_kernel_only compile_iff
assert_kernel_only inspect_old
assert_kernel_only conservative
assert_kernel_only supports_old
assert_kernel_only holds_old

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis
