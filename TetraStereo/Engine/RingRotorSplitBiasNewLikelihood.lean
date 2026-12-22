import TetraStereo.Engine.RingRotorSplitBiasNewFull

/-! # The full positive-drift likelihood on the observed range curve -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x y : ℝ}

theorem edge_limit (hx : 0 < x) :
    Tendsto (fun n => edge x (horizon n)) atTop (𝓝 1) := by
  have h := tendsto_exp_atBot.comp
    (horizon_limit.const_mul_atTop_of_neg (show -(2*x) < 0 by exact neg_neg_of_pos (by positivity)))
  simpa [edge,Function.comp_def] using h.const_sub 1

/-- Full-curve Radon–Nikodym derivative. The equality is pulled back
to a trajectory distributed as Brownian motion with drift x.
No distributional assumptions on switch levels are imposed. -/
theorem Process.curve_likelihood (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    ∀ᵐ ω ∂P.law x,
      ((P.curveLaw y).rnDeriv (P.curveLaw x) (rangeCurve ω)).toReal =
        y/x * exp (-(y-x)*shortfall ω) *
        ∏' r : switches ω, rangeFactor y r / rangeFactor x r := by
  filter_upwards [P.scaled_limit hx hy,P.saturated_scale hx,P.full_square hx] with ω ht he hs
  rw [(switch_quotient hs hx hy).tprod_eq]
  refine tendsto_nhds_unique ht ?_
  let v := y/x * exp (-(y-x)*shortfall ω) * (switchLap ω y / switchLap ω x)
  have h := ((edge_limit hx).div (edge_limit hy) one_ne_zero).const_mul v
  rw [div_one,mul_one] at h
  apply h.congr'
  filter_upwards [he] with n hn
  have hc := horizon_pos n
  have h₁ := edge_pos hx hc
  have h₂ := edge_pos hy hc
  have h₃ := switchLap_pos ω x
  simp only [v,Pi.div_apply]
  rw [hn y hy,hn x hx,show -(y-x)*shortfall ω =
    -y*shortfall ω - -x*shortfall ω by ring,exp_sub]
  field_simp

assert_kernel_only Process.curve_likelihood
end TetraStereo.Engine.RingSaddle.Wiener
