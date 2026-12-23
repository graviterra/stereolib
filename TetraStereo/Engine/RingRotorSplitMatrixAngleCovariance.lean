import TetraStereo.Engine.RingRotorSplitMatrixAngleProduct

/-! # The two-block bound for every continuous score curve, including an infinite clock -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (energy Admissible energy_analytic)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (E : ScoreCurve μ)
  {s t d : ℝ}

theorem covariance_upper (h : s ≤ t) :
    E.covariance s t ≤
      √(1-Profile.slope E.K s)*√(1-Profile.slope E.K t) +
      √(Profile.slope E.K s)*√(Profile.slope E.K t) := by
  let F := energy E.K
  let D := Profile.slope E.K
  have hf (x : ℝ) : HasDerivAt F (D x) x :=
    (energy_analytic E.good.analytic E.good.positive x).differentiableAt.hasDerivAt
  have hd : Differentiable ℝ D := fun x => (E.good.analytic_slope x).differentiableAt
  have hb (x) : D x ∈ Icc 0 1 := E.good.slope_bounds x
  have hs (x) : |deriv D x| ≤ 2*D x*(1-D x) := by
    exact abs_le.mpr ⟨by simpa only [neg_mul] using (E.good.speed x).1,(E.good.speed x).2⟩
  have he (x : ℝ) : HasDerivAt F (1-(1-D x)) x := by rw [sub_sub_cancel]; exact hf x
  have hg (x : ℝ) : HasDerivAt (fun y => y-F y) (1-D x) x := (hasDerivAt_id' x).sub (hf x)
  have hp := dual_decay (g := fun x => 1-D x) he (fun x => ((hd x).hasDerivAt.const_sub 1).differentiableAt)
    (fun x => ⟨sub_nonneg.mpr (hb x).2,sub_le_self _ (hb x).1⟩) (fun x => by
      rw [((hd x).hasDerivAt.const_sub 1).deriv,abs_neg,sub_sub_cancel]
      linarith only [hs x]) h
  have hq := dual_decay (g := D) hg hd hb hs h
  have hz := partitions (exp_pos _) (exp_pos _) (hb s) (hb t) hp hq
  rw [← exp_add,show -(F t-F s) + -(t-F t-(s-F s)) = -(t-s) by ring,
    show t-F t-(s-F s) = t-s-(F t-F s) by ring] at hz
  exact hz

assert_kernel_only covariance_upper
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
