import TetraStereo.Engine.RingRotorSplitBiasNewEarly

/-! # Weighted conditional identities for the earlier record time -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x c : ℝ}

theorem weighted_test {M : MeasurableSpace Ω} (hle : M ≤ m)
    {F G Z : Ω → ℝ} {d : ℝ} (hf : Integrable F μ) (hg : Integrable G μ)
    (hz : Measurable[M] Z) (hb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ d)
    (h : ∀ E : Set Ω, MeasurableSet[M] E →
      (∫ ω in E, F ω ∂μ) = ∫ ω in E, G ω ∂μ)
    {E : Set Ω} (he : MeasurableSet[M] E) :
    (∫ ω in E, Z ω * F ω ∂μ) = ∫ ω in E, Z ω * G ω ∂μ := by
  letI : MeasurableSpace Ω := m
  have hm := (hz.mono hle le_rfl).aestronglyMeasurable (μ := μ)
  have hfi : Integrable (Z*F) μ := hf.bdd_mul hm hb
  have hgi : Integrable (Z*G) μ := hg.bdd_mul hm hb
  have hc : μ[F | M] =ᵐ[μ] μ[G | M] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hg
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      (stronglyMeasurable_condExp.aestronglyMeasurable)
    intro S hS _
    rw [setIntegral_condExp hle hf hS,h S hS]
  have ha := condExp_mul_of_stronglyMeasurable_left hz.stronglyMeasurable hfi hf
  have hy := condExp_mul_of_stronglyMeasurable_left hz.stronglyMeasurable hgi hg
  exact (setIntegral_condExp hle hfi he).symm.trans
    ((integral_congr_ae (ae_restrict_of_ae (ha.trans
      (((EventuallyEq.refl _ Z).mul hc).trans hy.symm)))).trans (setIntegral_condExp hle hgi he))

def earlyRatio (B : ℝ → Ω → ℝ) (c s t : ℝ) (ω : Ω) :=
  priorClock B c (s+t) ω / priorClock B c t ω

theorem Process.earlyRatio_meas (P : Process μ ℱ B) (hc : 0 < c) (hs : 0 < s) (ht : 0 < t) :
    Measurable[switchData B c] (earlyRatio B c s t) :=
  (P.priorClock_seen hc (add_pos hs ht)).div (P.priorClock_seen hc ht)

omit m [IsProbabilityMeasure μ] in
theorem earlyRatio_bound (hs : 0 < s) (ht : 0 < t) {ω : Ω}
    (h : Summable (fun i => (ranges B c ω i)^2)) : ‖earlyRatio B c s t ω‖ ≤ 1 := by
  have ht' := (priorClock_bounds B c ht ω).1
  have hs' := (priorClock_bounds B c (add_pos hs ht) ω).1
  rw [earlyRatio,Real.norm_of_nonneg (div_pos hs' ht').le,div_le_one ht']
  exact lap_anti (modes_pos _) (modes_sum (prepend_sum 0 h.hasSum)).summable ht
    (le_add_of_nonneg_left hs.le)

theorem Process.early_shift (P : Process μ ℱ B) (hc : 0 < c) (hs : 0 < s) (ht : 0 < t)
    {A : Set Ω} (hA : MeasurableSet[switchData B c] A) :
    (∫ ω in A, exp (-(s*earlier B c ω + t*time B c ω)) ∂μ) =
    ∫ ω in A, earlyRatio B c s t ω * exp (-(t*time B c ω)) ∂μ := by
  have hL := P.completion_event hc
  have hf := Integrable.of_bound (P.exp_seen c t |>.mono (P.history_sub _) le_rfl
    |>.aestronglyMeasurable) 1 (P.exp_bound c ht)
  have hg := Integrable.of_bound (P.clock_seen hc ht |>.mono (P.history_sub _) le_rfl
    |>.aestronglyMeasurable) 1 (clock_bound B c ht (μ := μ))
  have hb := (P.summable_turns hc).mono (fun _ hw => earlyRatio_bound hs ht hw)
  rw [P.joint_record hc (fun _ hq => P.completion_cylinders hq.1) hL hs ht A hA,
    weighted_test (P.data_restart hc).sub hf hg (P.earlyRatio_meas hc hs ht) hb (hL t ht) hA]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (P.lap_completion hc)] with ω hw
  rw [hw t ht,rangeFactor_of_pos (by positivity) hc,earlyRatio,priorClock,priorClock]
  have hp : 0 < lap (rates 0 (ranges B c) ω) t := exp_pos _
  field_simp

assert_kernel_only Process.early_shift
end TetraStereo.Engine.RingSaddle.Wiener
