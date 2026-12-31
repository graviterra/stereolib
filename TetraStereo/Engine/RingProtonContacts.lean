import TetraStereo.Engine.RingContactCircle
import TetraStereo.Engine.RingDiolTargets

/-!
# From rational Cartesian points to exact distance-query selection

The Boolean computation is correct on every input, independent of the
diol fixture. The lists for this instance come from the computation.
All targets here are stationary points. A mutual distance between two
moving hydrogens is handled separately.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingProtonContacts

open OneCenter RingDiolCrystal RingDiolRelative RingOrientationTransfer
open RingContactCircle
open TetraStereo.Combinatorics.HexagonStrip
open scoped InnerProductSpace

abbrev Vec := RationalVector3

def sub (x y : Vec) : Vec := ⟨x.x-y.x,x.y-y.y,x.z-y.z⟩
def scale (k : ℚ) (x : Vec) : Vec := ⟨k*x.x,k*x.y,k*x.z⟩
def proj (v x : Vec) := scale (x.dot v / v.dot v) v
def norm2 (x : Vec) := x.dot x

def test (v x a b c : Vec) : Bool :=
  let n := scale (-1) ((sub b a).cross (sub c a))
  let d := proj v x
  let m := a.dot (b.cross c) + d.dot n
  decide (m < 0 ∧ norm2 (sub x d) * norm2 (sub n (proj v n)) < m^2)

noncomputable def E (x : Vec) : V := !₂[(x.x : ℝ), (x.y : ℝ), (x.z : ℝ)]

theorem subE (x y : Vec) : E (sub x y) = E x - E y := by
  ext i
  fin_cases i <;> simp [sub, E]

theorem scaleE (k : ℚ) (x : Vec) : E (scale k x) = (k : ℝ) • E x := by
  ext i
  fin_cases i <;> simp [scale, E]

theorem dotE (x y : Vec) : (x.dot y : ℝ) = ⟪E x,E y⟫_ℝ := by
  simp [RationalVector3.dot, E, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem crossE (x y : Vec) : E (x.cross y) = cp (E x) (E y) := by
  ext i
  fin_cases i <;> simp [RationalVector3.cross, E, cp]

theorem normE (x : Vec) : (norm2 x : ℝ) = ‖E x‖^2 := by
  rw [norm2, dotE, real_inner_self_eq_norm_sq]

theorem projE (v x : Vec) : E (proj v x) = foot (E v) (E x) := by
  rw [proj, scaleE, Rat.cast_div, dotE, dotE, real_inner_self_eq_norm_sq, foot]

theorem test_iff (v x a b c : Vec) :
    test v x a b c = true ↔
    ∀ y, Hit (E v) (E x) y → det (E a-y) (E b-y) (E c-y) < 0 := by
  let n := scale (-1) ((sub b a).cross (sub c a))
  let m := a.dot (b.cross c) + (proj v x).dot n
  have ns : E n = slope (E a) (E b) (E c) := by
    simp [n, scaleE, crossE, subE, slope]
  have D : (a.dot (b.cross c) : ℝ) = det (E a) (E b) (E c) := by
    simp [dotE, crossE, det, cp, PiLp.inner_apply, Fin.sum_univ_succ]
    ring
  have mm : (m : ℝ) = mean (E v) (E x) (E n) (det (E a) (E b) (E c)) := by
    unfold m
    rw [Rat.cast_add, D, dotE, projE, mean]
  change decide (m < 0 ∧ norm2 (sub x (proj v x)) * norm2 (sub n (proj v n)) < m^2) = true ↔ _
  rw [decide_eq_true_eq, exact_contact, ← ns, ← mm, off, off, ← projE, ← projE, ← subE,
    ← subE, ← normE, ← normE]
  norm_cast

def ray (i j : Idx) := (pts original i).displacement (pts original j)
theorem rayE (i j : Idx) : E (ray i j) = ref j - ref i := by
  ext k
  change E (ray i j) k =
    (RingAlkenePlanarity.scalar (pts original) (j,k) : ℝ) -
      (RingAlkenePlanarity.scalar (pts original) (i,k) : ℝ)
  fin_cases k <;> simp [E, ray, CartesianPoint3.displacement, RingAlkenePlanarity.scalar]

def flag (i : Idx) (q : Q Idx) (t : Idx) :=
  test (ray i t) (ray i q.1) (ray i q.2.1) (ray i q.2.2.1) (ray i q.2.2.2)

def Forces (i : Idx) (q : Q Idx) (t : Idx) : Prop :=
  ∀ z : V, ‖z - ref i‖ = ‖ref q.1 - ref i‖ → ‖z - ref t‖ = ‖ref q.1 - ref t‖ →
    det (ref q.2.1 - z) (ref q.2.2.1 - z) (ref q.2.2.2 - z) < 0

theorem flag_iff (i : Idx) (q : Q Idx) (t : Idx) : flag i q t = true ↔ Forces i q t := by
  rw [flag, test_iff]
  simp only [rayE, Hit, sub_sub_sub_cancel_right]
  constructor
  · intro h z b l
    have r := h (z - ref i) ⟨b,by rwa [sub_sub_sub_cancel_right]⟩
    simpa only [sub_sub_sub_cancel_right] using r
  intro h y hy
  have r := h (y + ref i) (by rw [add_sub_cancel_right]; exact hy.1)
    (by rw [show y + ref i - ref t = y - (ref t - ref i) by abel]; exact hy.2)
  simpa only [show ∀ z : V, z - (y + ref i) = z - ref i - y from fun z => by abel] using r

def targets : List Idx := [10,11,14,15,16,17,18,19,20,21,22,23]
def heavyA : List Idx := [1,2,3,4,5,6,7,8,9]
def heavyB : List Idx := [0,2,3,4,5,6,7,8,9]

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem screen :
    targets.filter (flag 0 first) = [11,16,18,23] ∧
    targets.filter (flag 1 second) = [10,15,19,23] ∧
    heavyA.filter (flag 0 first) = [4] ∧ heavyB.filter (flag 1 second) = [8] := by
  decide +kernel

assert_kernel_only subE
assert_kernel_only scaleE
assert_kernel_only dotE
assert_kernel_only crossE
assert_kernel_only normE
assert_kernel_only projE
assert_kernel_only test_iff
assert_kernel_only rayE
assert_kernel_only flag_iff
assert_kernel_only screen

end TetraStereo.Engine.RingProtonContacts
