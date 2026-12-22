import TetraStereo.Engine.RingRotorSplitBiasNewWeight

/-! # Earlier-time transform in a finite window of the drifted process -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x c : ℝ}

theorem Process.early_tilt (P : Process μ ℱ B) (hc : 0 < c) (hs : 0 < s) (hx : 0 < x)
    {A : Set Ω} (hA : MeasurableSet[curveData B c] A) :
    (∫ ω in A, terminal B x c ω * exp (-(s*earlier B c ω)) ∂μ) =
    ∫ ω in A, terminal B x c ω * earlyRatio B c s (x^2/2) ω ∂μ := by
  apply (P.curve_test_iff hc _ _).mpr _ A hA
  intro E hE
  let t := x^2/2
  have ht : 0 < t := by unfold t; positivity
  have hf := Integrable.of_bound (P.exp_seen c t |>.mono (P.history_sub _) le_rfl
    |>.aestronglyMeasurable) 1 (P.exp_bound c ht)
  have hg := hf.bdd_mul ((P.earlyRatio_meas hc hs ht).mono
    (P.data_restart hc).sub le_rfl).aestronglyMeasurable
      ((P.summable_turns hc).mono (fun _ hw => earlyRatio_bound hs ht hw))
  have hh : Integrable (fun ω => exp (-(s*earlier B c ω + t*time B c ω))) μ := by
    apply Integrable.of_bound
      ((aemeasurable_const.mul (P.earlier_meas hc)).add
        (aemeasurable_const.mul (P.time_meas c).aemeasurable)).neg.exp.aestronglyMeasurable 1
    filter_upwards [P.path,P.last_turn hc] with ω hp he
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff,earlier,he.1]
    exact neg_nonpos.mpr (add_nonneg (mul_nonneg hs.le (hp.hit_nonneg _))
      (mul_nonneg ht.le (hp.hit_nonneg _)))
  obtain ⟨V,hV,he⟩ := P.read_location hc
  have hZ : Measurable[switchData B c] (fun ω => exp (x*V ω)) := (measurable_const.mul hV).exp
  have hb : ∀ᵐ ω ∂μ, ‖exp (x*V ω)‖ ≤ exp (x*c) := by
    filter_upwards [he] with ω hw
    rw [← hw,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (P.value_bound hc.le ω)) hx.le
  have h := weighted_test (P.data_restart hc).sub hh hg hZ hb
    (fun _ ha => P.early_shift hc hs ht ha) hE
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · filter_upwards [ae_restrict_of_ae he] with ω hw
    rw [← hw,location,terminal,weight,← exp_add,← exp_add]
    unfold t
    congr 1
    ring
  · filter_upwards [ae_restrict_of_ae he] with ω hw
    rw [← hw,location,terminal,weight,mul_left_comm,← exp_add]
    unfold t
    rw [mul_comm (earlyRatio _ _ _ _ _)]
    congr 2
    ring

theorem Process.drift_test (P : Process μ ℱ B) (hc : 0 < c)
    {g : BrownianPath → ℝ} (hg : Measurable[P.canonical.history c] g)
    {A : Set BrownianPath} (hA : MeasurableSet[curveData atTime c] A) (x : ℝ) :
    (∫ ω in A, g ω ∂P.law x) =
      ∫ ω in A, terminal atTime x c ω * g ω ∂P.law 0 := by
  have Q := P.canonical
  have hh := Q.curve_le_history c _ hA
  have ha := Q.history_sub c _ hh
  have ht := (Q.term_history c x).mono (Q.history_sub c) le_rfl
  rw [← integral_indicator ha,P.drift_integral hc.le (hg.indicator hh),integral_indicator ha,
    stoppedTilt,setIntegral_withDensity_eq_setIntegral_toReal_smul ht.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g ha]
  exact integral_congr_ae (ae_of_all _ fun ω => by
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (show 0 ≤ terminal atTime x c ω from (exp_pos _).le)])

theorem Process.drift_early (P : Process μ ℱ B) (hc : 0 < c) (hs : 0 < s) (hx : 0 < x)
    {A : Set BrownianPath} (hA : MeasurableSet[curveData atTime c] A) :
    (∫ ω in A, exp (-(s*observedEarly c ω)) ∂P.law x) =
    ∫ ω in A, earlyRatio atTime c s (x^2/2) ω ∂P.law x := by
  have Q := P.canonical
  have hg : Measurable[Q.history c] (fun ω => exp (-(s*observedEarly c ω))) :=
    (measurable_const.mul (P.early_history hc)).neg.exp
  rw [P.drift_test hc hg hA,P.drift_test hc
    ((Q.earlyRatio_meas hc hs (show 0 < x^2/2 by positivity)).mono (Q.data_sub c) le_rfl) hA,
    ← Q.early_tilt hc hs hx hA]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (P.early_record 0 hc)] with ω hw
  rw [hw.1]

assert_kernel_only Process.drift_early
end TetraStereo.Engine.RingSaddle.Wiener
