import TetraStereo.Engine.RingRotorSplitMatrixCurveEndpoint

/-! # Control of both endpoint ratios without a finite spectral representation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (energy Admissible energy_analytic)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (E : ScoreCurve μ)
  {s t d : ℝ}

theorem dual_decay {F g : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (1-g x) x)
    (hg : Differentiable ℝ g) (hb : ∀ x, g x ∈ Icc 0 1)
    (hd : ∀ x, |deriv g x| ≤ 2*g x*(1-g x)) (h : s ≤ t) :
    exp (-(F t-F s)) ≤ 1 ∧
    exp (-(F t-F s))*√(g s) ≤ √(g t) ∧ exp (-(F t-F s))*√(g t) ≤ √(g s) := by
  have hf : Monotone F := monotone_of_deriv_nonneg
    (fun x => (hF x).differentiableAt) fun x => by
      rw [(hF x).deriv]; exact sub_nonneg.mpr (hb x).2
  have hi (x : ℝ) := ((hF x).const_mul (2:ℝ)).exp.mul (hg x).hasDerivAt
  have hj (x : ℝ) := ((hF x).const_mul (-2:ℝ)).exp.mul (hg x).hasDerivAt
  have hu : Monotone (fun x => exp (2*F x)*g x) := by
    refine monotone_of_deriv_nonneg (fun x => (hi x).differentiableAt) fun x => ?_
    erw [(hi x).deriv]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hd x)).1 (exp_pos (2*F x)).le]
  have hv : Antitone (fun x => exp (-2*F x)*g x) := by
    refine antitone_of_deriv_nonpos (fun x => (hj x).differentiableAt) fun x => ?_
    erw [(hj x).deriv]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hd x)).2 (exp_pos (-2*F x)).le]
  refine ⟨exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr (hf h))),?_,?_⟩
  · apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow,sq_sqrt (hb s).1,sq_sqrt (hb t).1,← exp_nat_mul,Nat.cast_ofNat,
      show 2 * -(F t-F s) = 2*F s - 2*F t by ring,exp_sub,div_mul_eq_mul_div,
      div_le_iff₀ (exp_pos _),mul_comm (g t)]
    exact hu h
  · apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow,sq_sqrt (hb t).1,sq_sqrt (hb s).1,← exp_nat_mul,Nat.cast_ofNat,
      show 2 * -(F t-F s) = -2*F t - -2*F s by ring,exp_sub,div_mul_eq_mul_div,
      div_le_iff₀ (exp_pos _),mul_comm (g s)]
    exact hv h

assert_kernel_only dual_decay
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
