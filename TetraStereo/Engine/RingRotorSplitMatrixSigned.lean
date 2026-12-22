import TetraStereo.Engine.RingRotorSplitMatrixReported

/-! # Signal strength at each physical observation time -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

namespace Joint
variable {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L)
include J


theorem size (n : ℕ) :
    signal S a n ≠ 0 ∧
    α/(2*σ)*‖S.P (n+1) a‖ ≤ |signal S a n| ∧
    |signal S a n| ≤ ((1+α)/σ/ρ)*‖S.P (n+1) a‖ := by
  have hσ := H.amplitude
  have hα := H.friction
  have hρ := H.positive
  have hh : ρ*‖S.P n a‖ ≤ ‖S.P (n+1) a‖ ∧ ‖S.P (n+1) a‖ ≤ ‖S.P n a‖ :=
    H.limits n _
  refine ⟨J.nonzero n,?_⟩
  rw [magnitude]
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm |S.base a n|]
    exact (mul_le_mul_of_nonneg_left hh.2 hα.le).trans (H.pivot_lower n)
  · have he : |S.base a n| ≤ ‖S.T (n+1) a‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (S.T (n+1) a) (S.pivot a n)
    refine (he.trans (H.exposure_bound n a)).trans ?_
    rw [div_mul_eq_mul_div _ ρ, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hρ).mpr hh.1) (by positivity)

theorem signal_phase {c p : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c)) :
    Summable (fun j => signal S a j ^ 2) ↔ 1 < p := by
  have he := Turn.power_criterion hc ht
  rw [← summable_nat_add_iff 1] at he
  have hα := H.friction
  have hσ := H.amplitude
  have hρ := H.positive
  rw [← he]
  constructor
  · intro h
    rw [← summable_mul_left_iff (show (α/(2*σ))^2 ≠ 0 by positivity)]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) h
    rw [← mul_pow,← sq_abs (signal _ _ _)]
    exact pow_le_pow_left₀ (by positivity) (J.size j).2.1 2
  · intro h
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) (h.mul_left (((1+α)/σ/ρ)^2))
    rw [← mul_pow,← sq_abs (signal _ _ _)]
    exact pow_le_pow_left₀ (by positivity) (J.size j).2.2 2

assert_kernel_only size
assert_kernel_only signal_phase
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
