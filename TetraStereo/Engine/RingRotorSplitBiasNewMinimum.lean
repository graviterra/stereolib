import TetraStereo.Engine.RingRotorSplitBiasNewPass

/-!
# Conditional Laplace transform at the ultimate minimum

The time is the first attainment of the ultimate minimum. Integer range
windows eventually have precisely this earlier record time. We need no
Markov property at that retrospective time.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x c : ℝ}

theorem Process.prior_eventual (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, ∀ᶠ n in atTop, ∀ t > 0,
      priorClock atTime (horizon n) t ω = switchLap ω (√(2*t)) := by
  filter_upwards [P.full_list hx,P.full_square hx] with ω hw hs
  filter_upwards [hw] with n hn
  obtain ⟨_,hv,hi,he⟩ := hn
  intro t ht
  have hh := (switch_product hs (show 0 < √(2*t) by positivity)).tprod_eq
  rw [priorClock,lap_rates hi ht 0,rangeFactor_zero,one_mul,
    ← hh,← he,tprod_range _ hv.ordered.injective]

theorem Process.minimum_laplace (P : Process μ ℱ B) (hx : 0 < x) (hs : 0 < s) :
    (P.law x)[fun ω => exp (-(s*minimumTime ω)) | entireCurve] =ᵐ[P.law x]
      fun ω => switchLap ω (√(x^2+2*s)) / switchLap ω x := by
  have ht : 0 < x^2/2 := by positivity
  apply P.pass_prediction (F := fun n ω => exp (-(s*observedEarly (horizon n) ω)))
    (G := fun n => earlyRatio atTime (horizon n) s (x^2/2))
  · intro n
    have he := (P.early_history (horizon_pos n)).mono (P.canonical.history_sub _) le_rfl
    exact (measurable_const.mul he).neg.exp
  · intro n
    filter_upwards [P.early_record x (horizon_pos n)] with ω hw
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hs.le hw.2.1)
  · filter_upwards [P.minimum_eventual hx] with ω hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw] with n hn
    rw [hn]
  · intro n
    exact P.canonical.earlyRatio_meas (horizon_pos n) hs ht
  · intro n
    filter_upwards [P.drift_square x (horizon_pos n)] with ω hw
    exact earlyRatio_bound hs ht hw
  · filter_upwards [P.prior_eventual hx] with ω hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw] with n hn
    rw [earlyRatio,hn _ (add_pos hs ht),hn _ ht,
      show 2*(s+x^2/2) = x^2+2*s by ring,show 2*(x^2/2) = x^2 by ring,sqrt_sq hx.le]
  · exact fun n _ hA => P.drift_early (horizon_pos n) hs hx hA

theorem Process.minimum_product (P : Process μ ℱ B) (hx : 0 < x) (hs : 0 < s) :
    (P.law x)[fun ω => exp (-(s*minimumTime ω)) | entireCurve] =ᵐ[P.law x]
      fun ω => ∏' r : switches ω, rangeFactor (√(x^2+2*s)) r / rangeFactor x r := by
  filter_upwards [P.minimum_laplace hx hs,P.full_square hx] with ω hw hi
  exact hw.trans (switch_quotient hi hx (by positivity)).tprod_eq.symm

assert_kernel_only Process.minimum_product
end TetraStereo.Engine.RingSaddle.Wiener
