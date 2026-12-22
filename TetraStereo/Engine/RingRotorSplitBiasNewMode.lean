import TetraStereo.Engine.RingRotorSplitWienerProductBrownian

/-!
# Log-convexity of the normalized likelihood in squared drift

The exponential mode expansion and elementary AM–GM suffice.
-/
set_option autoImplicit false
noncomputable section
open Real Filter Topology
namespace TetraStereo.Engine.RingSaddle.Clock

variable {ι : Type*} {a : ι → ℝ} {x y z c u : ℝ}

theorem lap_anti (ha : ∀ i, 0 ≤ a i) (h : Summable a)
    (hx : 0 < x) (hxy : x ≤ y) : lap a y ≤ lap a x := by
  rw [lap,lap,exp_le_exp,neg_le_neg_iff,exponent,exponent]
  exact (log_sum ha h hx).tsum_le_tsum
    (fun i => log_le_log (by have := ha i; positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right hxy (ha i)) _)) (log_sum ha h (hx.trans_le hxy))

private theorem log_mid (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 2*z = x+y) (hu : 0 ≤ u) :
    log (1+x*u) + log (1+y*u) ≤ log (1+z*u) + log (1+z*u) := by
  rw [← log_mul (by positivity) (by positivity),← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  rw [show z = (x+y)/2 by linarith]
  nlinarith only [sq_nonneg ((x-y)*u)]

theorem lap_mid (ha : ∀ i, 0 ≤ a i) (h : Summable a)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : 2*z = x+y) :
    lap a z ^ 2 ≤ lap a x * lap a y := by
  have h₁ := log_sum ha h hx
  have h₂ := log_sum ha h hy
  have h₃ := log_sum ha h hz
  have h4 := (h₁.add h₂).tsum_le_tsum (fun i => log_mid hx hy hz he (ha i)) (h₃.add h₃)
  rw [h₁.tsum_add h₂,h₃.tsum_add h₃] at h4
  rw [lap,lap,lap,sq,← exp_add,← exp_add,exp_le_exp]
  unfold exponent
  simp only [← neg_add,neg_le_neg_iff]
  exact h4

def edge (k c : ℝ) := 1 - exp (-(2*k*c))

theorem edge_pos (hx : 0 < x) (hc : 0 < c) : 0 < edge x c := by
  rw [edge,sub_pos,exp_lt_one_iff]
  exact neg_neg_of_pos (by positivity)

theorem edge_mono (h : x ≤ y) (hc : 0 < c) : edge x c ≤ edge y c :=
  sub_le_sub_left (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (by linarith) hc.le))) _

theorem edge_mid (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (h : x+y ≤ 2*z) : edge x c * edge y c ≤ edge z c ^ 2 := by
  have hm : (x+y)/2 ≤ z := by linarith
  apply le_trans _ (pow_le_pow_left₀ (edge_pos (by positivity) hc).le (edge_mono hm hc) 2)
  unfold edge
  rw [show -(2*x*c) = -(x*c)+ -(x*c) by ring,
    show -(2*y*c) = -(y*c)+ -(y*c) by ring,
    show -(2*((x+y)/2)*c) = -(x*c)+ -(y*c) by ring,
    exp_add,exp_add,exp_add]
  nlinarith only [sq_nonneg (exp (-(x*c)) - exp (-(y*c)))]

assert_kernel_only lap_anti
assert_kernel_only lap_mid
assert_kernel_only edge_mid
end TetraStereo.Engine.RingSaddle.Clock
