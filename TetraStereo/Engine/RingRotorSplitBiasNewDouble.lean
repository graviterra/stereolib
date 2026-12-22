import TetraStereo.Engine.RingRotorSplitBiasNewTurns

/-! # Doubling the drift controls the last turn and the endpoint deficit -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable {x c u : ℝ} {ω : BrownianPath}

private theorem tail_scale (hx : 0 < x)
    (hs : Summable (fun i => (ranges atTime c ω i)^2)) :
    scaled c x ω = rangeFactor x (ranges atTime c ω 0) *
    likelihoodScale c (location atTime c ω) (modes (fun i => ranges atTime c ω (i+1))) x := by
  have ht := (summable_nat_add_iff 1).mpr hs
  have hh : 0 < x^2/2 := by positivity
  have he := (lap_hasProd ht hh).tprod_eq
  rw [scaled,likelihoodScale,likelihoodScale,lap_rates hs hh 0,rangeFactor_zero,one_mul,
    tprod_eq_zero_mul' (f := fun i => rangeFactor (√(2*(x^2/2))) (ranges atTime c ω i)) (lap_hasProd ht hh).multipliable,he,
    show 2*(x^2/2) = x^2 by ring,sqrt_sq hx.le]
  ring

private theorem double_factor (hx : 0 < x) (hu : 0 < u) :
    cosh (x*u) * rangeFactor (2*x) u = rangeFactor x u := by
  rw [rangeFactor_of_pos (by positivity) hu,rangeFactor_of_pos hx hu,
    mul_assoc, sinh_two_mul]
  have h := cosh_pos (x*u)
  field_simp

private theorem double_scale {a : ℕ × ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a)
    (hx : 0 < x) (hc : 0 < c) (u : ℝ) :
    exp (x*(c-u)) * likelihoodScale c u a (2*x) ≤ likelihoodScale c u a x := by
  have h : 0 < lap a (x^2/2) := exp_pos _
  have h' := lap_anti ha hs (show 0 < x^2/2 by positivity)
    (show x^2/2 ≤ (2*x)^2/2 by nlinarith [sq_nonneg x])
  rw [likelihoodScale,likelihoodScale,← mul_div_assoc,← mul_assoc, mul_left_comm
    (exp (x*(c-u))) (2*c), ← exp_add, show x*(c-u)+2*x*(u-c) = x*(u-c) by ring]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h' (by positivity))
    (edge_pos hx hc) (edge_mono (by linarith) hc)

theorem double_control (hx : 0 < x) (hc : 0 < c)
    (hs : Summable (fun i => (ranges atTime c ω i)^2)) (hr : 0 < ranges atTime c ω 0) :
    exp (x*(c-location atTime c ω)) * cosh (x*ranges atTime c ω 0) *
      scaled c (2*x) ω ≤ scaled c x ω := by
  rw [tail_scale hx hs,tail_scale (show 0 < 2*x by positivity) hs]
  have hf := (rangeFactor_mem (show 0 < x^2/2 by positivity) (ranges atTime c ω 0)).1
  rw [show 2*(x^2/2) = x^2 by ring,sqrt_sq hx.le] at hf
  rw [mul_assoc (exp _),← mul_assoc (cosh _),double_factor hx hr,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (double_scale (modes_pos _)
    (modes_sum ((summable_nat_add_iff 1).mpr hs).hasSum).summable hx hc _) hf.le

assert_kernel_only double_control
end TetraStereo.Engine.RingSaddle.Wiener
