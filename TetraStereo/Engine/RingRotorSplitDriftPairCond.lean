import TetraStereo.Engine.RingRotorSplitDriftPairIndep

/-! # Conditioning the joint duration transform on the observed curve -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t c x q : ℝ}


theorem Process.drift_trace (P : Process μ ℱ B) (hc : 0 < c) (x : ℝ)
    {Z : BrownianPath → ℝ} (hz : Measurable[switchData atTime c] Z) :
    AEStronglyMeasurable[curveData atTime c] Z (P.law x) := by
  let G := {ω : BrownianPath | Extrema.Path (track atTime ω)}
  let i : G → BrownianPath := Subtype.val
  have he := trace_eq (B := atTime) (G := G) (fun _ hw => hw) (fun ω => ω.start) hc
  have ht : StronglyMeasurable[MeasurableSpace.comap i (switchData atTime c)]
      (Z ∘ i) := hz.stronglyMeasurable.comp_measurable (comap_measurable i)
  rw [show MeasurableSpace.comap i _ = _ from he.symm] at ht
  have hv : ∃ v : BrownianPath → ℝ, StronglyMeasurable[curveData atTime c] v ∧
      Z ∘ i = v ∘ i := by
    letI := curveData atTime c
    exact ht.exists_eq_measurable_comp
  obtain ⟨v,hv,h⟩ := hv
  exact ⟨v,hv,(P.drift_path x).mono fun ω hw => congrFun h ⟨ω,hw⟩⟩

theorem Process.drift_joint_cond (P : Process μ ℱ B) (hc : 0 < c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ) :
    (P.law x)[pairedDuration atTime c s t | curveData atTime c] =ᵐ[P.law x]
      shiftedPair atTime c s t (x^2/2) := by
  have Q := P.canonical
  have hu : AEMeasurable (earlier atTime c) (P.law x) :=
    ((P.early_history hc).mono (Q.history_sub _) le_rfl).aemeasurable.congr
      ((P.early_record x hc).mono fun _ hw => hw.1)
  have hv : AEMeasurable (finalDuration atTime c) (P.law x) :=
    (Q.time_meas c).aemeasurable.sub hu
  have hf : Integrable (pairedDuration atTime c s t) (P.law x) := by
    refine Integrable.of_bound ((aemeasurable_const.mul hu).add
      (aemeasurable_const.mul hv)).neg.exp.aestronglyMeasurable 1 ?_
    filter_upwards [P.early_record x hc,P.drift_path x,P.drift_valid x hc] with ω hw hp hy
    have he : earlier atTime c ω = time atTime (ranges atTime c ω 0) ω :=
      hw.1.symm.trans ((hp.hit_left (hy.positive 0)).comp (priorLevel_left hy)).limsup_eq
    rw [pairedDuration,Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff,finalDuration,he]
    exact neg_nonpos.mpr (add_nonneg (mul_nonneg hs (hp.hit_nonneg _))
      (mul_nonneg ht (sub_nonneg.mpr (hp.hit_mono hy.below.le))))
  have hc' := (Q.curve_le_history c).trans (Q.history_sub _)
  have hq : 0 ≤ x^2/2 := by positivity
  have hz := P.drift_trace hc x (Q.shift_seen hc hs hq t)
  have hg : Integrable (shiftedPair atTime c s t (x^2/2)) (P.law x) := by
    refine Integrable.of_bound (hz.mono hc') (1 * ‖delayRatio c t (x^2/2)‖) ?_
    filter_upwards [P.drift_square x hc] with ω hw
    rw [shiftedPair,norm_mul]
    exact mul_le_mul_of_nonneg_right (ratio_bound hs hq hw) (norm_nonneg _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hc' hf (fun _ _ _ => hg.integrableOn) ?_ hz
  intro A ha _
  exact (P.drift_joint hc hs ht x A ha).symm

assert_kernel_only Process.drift_joint_cond
end TetraStereo.Engine.RingSaddle.Wiener
