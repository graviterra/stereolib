import TetraStereo.Engine.RingRotorSplitLadderNonneg
import TetraStereo.Engine.RingRotorSplitAngularMean

/-! # A dimension-free secant formula using the two complementary increments -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral
open Inverse Arc
open TetraStereo.Engine.RingSaddle.Profile (energy slope Admissible energy_analytic)
open TetraStereo.Engine.RingSaddle.Profile.Block (angular angular_cont)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

structure ScoreCurve (μ : Measure Ω) where
  K : Curve
  good : Admissible K
  Z : ℝ → Ω → ℝ
  measurable_Z : ∀ t, Measurable (Z t)
  Z_continuous : ∀ ω, Continuous (fun t => Z t ω)
  both : ∀ᵐ ω ∂μ, Mesh.Both (fun t => Z t ω)
  zero : ∀ t, ∀ᵐ ω ∂μ, Z t ω ≠ 0
  pair : ∀ s t, PairLaw μ (Z s) (Z t) (mix (t-s) (energy K t-energy K s))
  bound : ∀ s t, mix (t-s) (energy K t-energy K s) ∈ Icc (-1:ℝ) 1

namespace ScoreCurve
variable (E : ScoreCurve μ)

def covariance (s t : ℝ) := mix (t-s) (energy E.K t-energy E.K s)
def pace := angular E.K
def secant (s t : ℝ) := (2-2*E.covariance s t)/(t-s)^2

theorem pace_cont : Continuous E.pace := angular_cont E.good
theorem covariance_abs (s t : ℝ) : -1 ≤ E.covariance s t ∧ E.covariance s t ≤ 1 := E.bound s t
theorem velocity_opposite [IsProbabilityMeasure μ] (s t : ℝ) :
    μ.real {w | E.Z s w * E.Z t w < 0} = arccos (E.covariance s t) / π :=
  (E.pair s t).disagreement (E.measurable_Z s) (E.measurable_Z t)
    (E.bound s t).1 (E.bound s t).2

lemma inc_limit {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x) {a b : ℕ → ℝ} {x : ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 x)) (hlt : ∀ n, a n < b n) :
    Tendsto (fun n => (1-exp (-(f (b n)-f (a n))))/(b n-a n)) atTop (𝓝 (deriv f x)) := by
  let g := fun y => exp (-f y)
  have hg : ∀ y, AnalyticAt ℝ g y := fun y => (analyticAt_rexp).comp (hf y).neg
  have ht := squeeze_slope (f := g) (fun y => (hg y).differentiableAt)
    (continuous_iff_continuousAt.mpr fun y => (hg y).deriv.continuousAt) ha hb hlt
  have hu := ht.neg.div ((hg x).continuousAt.tendsto.comp ha) (exp_pos _).ne'
  have hd : deriv g x = exp (-f x) * -deriv f x := (hf x).differentiableAt.hasDerivAt.neg.exp.deriv
  have h0 : -(deriv g x) / g x = deriv f x := by rw [hd]; unfold g; field_simp
  rw [h0] at hu
  refine hu.congr fun n => ?_
  simp only [Pi.div_apply, Function.comp_apply, g, neg_sub, exp_sub, exp_neg]
  field_simp
  ring

theorem secant_limit {a b : ℕ → ℝ} {x : ℝ} (ha : Tendsto a atTop (𝓝 x))
    (hb : Tendsto b atTop (𝓝 x)) (hlt : ∀ n, a n < b n) :
    Tendsto (fun n => E.secant (a n) (b n)) atTop
      (𝓝 (Profile.slope E.K x*(1-Profile.slope E.K x))) := by
  have he := energy_analytic E.good.analytic E.good.positive
  have hg := inc_limit (f := fun y => y-energy E.K y)
    (fun y => analyticAt_id.sub (he y)) ha hb hlt
  have hj : HasDerivAt (fun y => y-energy E.K y) (1-Profile.slope E.K x) x :=
    (hasDerivAt_id' x).sub (he x).differentiableAt.hasDerivAt
  rw [hj.deriv] at hg
  have hd : Tendsto (fun n => 1+exp (-(b n-a n))) atTop (𝓝 (2:ℝ)) := by
    simpa [one_add_one_eq_two] using ((hb.sub ha).neg.rexp.const_add 1)
  have hu := (((inc_limit he ha hb hlt).mul hg).const_mul 2).div hd two_ne_zero
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hu
  refine hu.congr fun n => ?_
  simp only [secant,covariance,mix,Pi.div_apply]
  rw [show b n - energy E.K (b n) - (a n - energy E.K (a n)) =
    b n-a n-(energy E.K (b n)-energy E.K (a n)) by ring]
  generalize b n-a n = d
  generalize energy E.K (b n)-energy E.K (a n) = z
  have hh : exp (-d) = exp (-z)*exp (-(d-z)) := by rw [← exp_add]; congr 1; ring
  rw [hh]
  field_simp
  ring

assert_kernel_only secant_limit
end ScoreCurve
end TetraStereo.Engine.RingSaddle.Spectral
