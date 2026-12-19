import TetraStereo.Combinatorics.UniversalMolValenceAxisTiltPair

/-!
# Angular conditions for all marked axes of an expanded graph

The caller supplies a common rational lower bound for the squared
alignment margin. Every tested site has its own angular reference
direction, and every bond shares the same physical atom coordinates.
An absent side contributes no variable. At one the formulas implement
exactly the pointwise planar reading, including the one-arm cases.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
open HexagonStrip OneCenter Universal.Twist MolDirection UniversalCarbon
open Universal
open MolQuery (PointMap Rows)

variable (m : RawMolecule) (q : ℚ)

abbrev Code (m : RawMolecule) := Formula (Coord (Fin m.atomCount))

def Holds (p : PointMap m) : Prop := Conditions m (Check q p)

def scan (d : RawBond) : Option (Code m) := do
  let a ← wing? m d.source (arms m d.source d.target)
  let b ← wing? m d.target (arms m d.target d.source)
  return test q position a b

def gather : List RawBond → Option (Code m)
  | [] => some .top
  | d :: ds => do
    let a ← scan m q d
    let b ← gather ds
    return a.and b

def compile? : Option (Code m) :=
  let ms := markers m
  let ds := axes m
  if accounted ms ds then gather m q (touchedOn ms ds) else none

private def Sat (P : Code m → Prop) (x : Option (Code m)) : Prop :=
  ∃ f, x = some f ∧ P f

variable (P : Code m → Prop)

private theorem scan_spec (d : RawBond) :
    Sat m P (scan m q d) ↔ ∃ a b, Endpoints m d a b ∧ P (test q position a b) := by
  simp only [scan,Sat,Endpoints,← wing_iff]
  cases wing? m d.source (arms m d.source d.target) <;>
    cases wing? m d.target (arms m d.target d.source) <;> simp

variable (yes : P .top) (both_ok : ∀ a b, P (a.and b) ↔ P a ∧ P b)
include yes both_ok

private theorem gather_spec (ds : List RawBond) :
    Sat m P (gather m q ds) ↔ ∀ d ∈ ds, Sat m P (scan m q d) := by
  induction ds with
  | nil => simp [Sat,gather,yes]
  | cons d ds ih =>
    rw [List.forall_mem_cons,← ih,gather]
    cases scan m q d <;> cases gather m q ds <;> simp [Sat,both_ok]

private theorem compilation_spec : Sat m P (compile? m q) ↔
    Conditions m (fun a b => P (test q position a b)) := by
  unfold compile?
  dsimp only
  split
  · next h =>
    simp only [Conditions,(accounted_iff m).mp h,true_and,touched,
      gather_spec m q P yes both_ok,scan_spec]
  · next h => simp [Conditions,← accounted_iff,h,Sat]

omit yes both_ok in
theorem supported_iff : (compile? m q).isSome = true ↔ Axis.Supported m := by
  simpa only [Sat,and_true,Option.isSome_iff_exists,Axis.Supported] using
    compilation_spec m q (fun _ => True) trivial (fun _ _ => by simp)

omit yes both_ok in
theorem compile_iff (ρ : Coord (Fin m.atomCount) → ℝ) :
    (∃ f, compile? m q = some f ∧ f.Holds ρ) ↔ Holds m q (decode ρ) := by
  have spec := compilation_spec m q (fun f => f.Holds ρ) trivial (fun _ _ => Iff.rfl)
  simpa only [Sat,Holds,decode,test_iff] using spec

omit yes both_ok in
theorem planar (p : PointMap m) : Holds m 1 p ↔ Axis.Holds m p := by
  simp only [Holds,Axis.Holds,Conditions,test_planar]

omit yes both_ok in
theorem realizes {f : Code m} (h : compile? m q = some f) (p : PointMap m) :
    f.Holds (encode p) ↔ Holds m q p := by
  simpa [h,decode_encode] using compile_iff m q (encode p)

assert_kernel_only supported_iff
assert_kernel_only compile_iff
assert_kernel_only planar
assert_kernel_only realizes

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
