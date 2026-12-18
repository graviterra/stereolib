import TetraStereo.Combinatorics.UniversalMolResonancePhaseCurve
import TetraStereo.Combinatorics.UniversalMolResonancePhaseScalar
import Mathlib.Data.Real.Sqrt

/-!
# The turning point of the zero-field transition

For fixed x > 0 the conic and scalar parts of the phase boundary
meet at z = turn x, y = peak x. On the far side of the turning point
a direct divided difference proves strict growth of the scalar test
with z. No differentiation of implicit eigenvalues is needed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
noncomputable section

def turn (x : ℝ) := (2*Real.sqrt 85-13)*x/19
def peak (x : ℝ) := (x+5*turn x)/4

theorem peak_formula (x : ℝ) : peak x = (5*Real.sqrt 85-23)*x/38 := by
  unfold peak turn
  ring

theorem turn_bounds (x : ℝ) (hx : 0 < x) :
    0 < turn x ∧ 2*x < 7*turn x ∧ turn x < x/3 ∧ x/2 < peak x ∧ peak x < x := by
  have dlo : (129 : ℝ)/14 < Real.sqrt 85 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have dhi : Real.sqrt 85 < (29 : ℝ)/3 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr
    (by norm_num)
  have l := mul_lt_mul_of_pos_right dlo hx
  have u := mul_lt_mul_of_pos_right dhi hx
  unfold peak turn
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [hx,l,u]

theorem turn_eq (x : ℝ) :
    9*x^2 - 26*x*turn x - 19*turn x^2 = 0 := by
  unfold turn
  linear_combination (-4*x^2/19) * (Real.sq_sqrt (show (0 : ℝ) ≤ 85 by norm_num))

theorem turn_curve (x : ℝ) : D x (peak x) (turn x) = 0 := by
  unfold peak
  linarith only [curve_vertex x (turn x), turn_eq x]

theorem vertex_pos (x z : ℝ) (hz : 0 < z) (hle : z < turn x) :
    0 < D x ((x+5*z)/4) z := by
  have hx : 0 < x := by
    by_contra! n
    have hp : 0 < 2*Real.sqrt 85-13 := by
      linarith [show (9 : ℝ) < Real.sqrt 85 by exact Real.lt_sqrt_of_sq_lt (by norm_num)]
    have bad := mul_nonpos_of_nonneg_of_nonpos hp.le n
    unfold turn at hle
    linarith
  have g := mul_pos (sub_pos.mpr hle) (show 0 < 26*x+19*(turn x+z) by linarith)
  linarith only [g,curve_vertex x z,turn_eq x]

/-- A fixed base exchange at least x/2 makes the conic strictly
increase on the physical range 0 ≤ z ≤ x. -/
theorem D_step (x y z w : ℝ) (hx : 0 < x) (hy : x/2 ≤ y)
    (hzw : z < w) (hw : w ≤ x) : D x y z < D x y w := by
  have hp := mul_pos (sub_pos.mpr hzw) (show 0 < 12*y-2*x-z-w by linarith)
  unfold D
  linarith only [hp]

private def slope (x y z w : ℝ) :=
  let v := x-z
  let t := w-z
  let u := x-w
  (5*z-2*v)*(3*v^2/2+13*v*z/4+9*z^2/8) + 3*z^3/8 +
    y*(19*z^2+30*v*z+5*v^2+(9*z-v-y)*y) +
    t*(2*z^2+5*t^2+5*u^2+10*z*t+13*z*u+11*t*u+y*(10*x-6*z-2*t+5*y))

set_option maxHeartbeats 900000 in
private theorem diff (x y z w : ℝ) :
    2*(Q x y w 0-Q x y z 0) = (w-z)*slope x y z w := by
  unfold Q P R r a b d ell slope
  ring

/-- The scalar test increases strictly from the turning point onward
for every base on the scalar side. The endpoint w = x is included. -/
theorem scalar_z_step (x y z w : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (hz : turn x ≤ z) (hzw : z < w) (hw : w ≤ x) (hb : y ≤ (x+5*z)/4) :
    Q x y z 0 < Q x y w 0 := by
  obtain ⟨tp,lo,_⟩ := turn_bounds x hx
  have zp := tp.trans_le hz
  have vp : 0 < x-z := by linarith
  have up := sub_nonneg.mpr hw
  have dt := sub_pos.mpr hzw
  have t1 : 0 < 5*z-2*(x-z) := by linarith
  have t2 : 0 < 9*z-(x-z)-y := by linarith
  have t3 : 0 < 10*x-6*z-2*(w-z)+5*y := by linarith
  have hp : 0 < slope x y z w := by
    unfold slope
    dsimp only
    positivity
  linarith only [mul_pos dt hp,diff x y z w]

assert_kernel_only peak_formula
assert_kernel_only turn_bounds
assert_kernel_only turn_eq
assert_kernel_only turn_curve
assert_kernel_only vertex_pos
assert_kernel_only D_step
assert_kernel_only scalar_z_step
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
