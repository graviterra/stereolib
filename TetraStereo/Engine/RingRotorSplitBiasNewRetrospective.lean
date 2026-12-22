import TetraStereo.Engine.RingRotorSplitBiasNewOffset
import TetraStereo.Engine.RingRotorSplitBiasNewConditional

/-! # Retrospective time and offset under an arbitrary positive drift -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x y : ℝ}

theorem Process.ratio_change (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y)
    {f : BrownianPath → ℝ} (hf : Measurable[entireCurve] f) :
    (∫ ω, P.ratio x y ω * f ω ∂P.law x) = ∫ ω, f ω ∂P.law y := by
  rw [entire_comap] at hf
  obtain ⟨g,hg,rfl⟩ := hf.stronglyMeasurable.exists_eq_measurable_comp
  have hm := rangeCurve_meas.mono P.whole_sub le_rfl
  have h := integral_rnDeriv_smul (P.curve_ac hx hy) (f := g)
  have hh := ((Measure.measurable_rnDeriv (P.curveLaw y) (P.curveLaw x)).ennreal_toReal.mul
    hg.measurable).aestronglyMeasurable (μ := P.curveLaw x)
  simp only [smul_eq_mul] at h
  unfold curveLaw at h hh
  rw [integral_map hm.aemeasurable hh,integral_map hm.aemeasurable hg.aestronglyMeasurable] at h
  exact h

theorem Process.offset_nonneg (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, 0 ≤ observedOffset ω := by
  filter_upwards [P.offset_eq hx,P.saturates hx,P.drift_path x] with ω he hw hp
  obtain ⟨K,hK,h⟩ := hw
  rw [he]
  have h₁ := (P.canonical.top_mem hK.le hp).2
  rw [(h _ le_rfl).2.2] at h₁
  linarith

theorem Process.minimum_comparison (P : Process μ ℱ B) (hx : 0 < x) (hs : 0 < s) :
    let y := √(x^2+2*s)
    (P.law x)[fun ω => exp (-(s*minimumTime ω)) | entireCurve] =ᵐ[P.law x]
      fun ω => x/y * P.ratio x y ω * exp ((y-x)*observedOffset ω) := by
  intro y
  have hy : 0 < y := by unfold y; positivity
  filter_upwards [P.minimum_product hx hs,P.curve_likelihood hx hy,P.offset_eq hx]
    with ω hw hh he
  rw [hw,ratio,hh,he]
  change (∏' r : switches ω, rangeFactor y r / rangeFactor x r) = _
  rw [neg_mul,exp_neg]
  field_simp

theorem Process.minimum_mixed (P : Process μ ℱ B) (hx : 0 < x) (hs : 0 < s) (ht : 0 ≤ t) :
    let y := √(x^2+2*s)
    (∫ ω, exp (-(s*minimumTime ω + t*observedOffset ω)) ∂P.law x) =
      x/y * ∫ z, exp ((y-x-t)*z) ∂expMeasure (2*y) := by
  intro y
  have hy : 0 < y := by unfold y; positivity
  let f := fun ω => exp (-(s*minimumTime ω))
  let g := fun ω => exp (-(t*observedOffset ω))
  have hm : Measurable[entireCurve] g := (measurable_const.mul offset_seen).neg.exp
  have hi : Integrable f (P.law x) := by
    apply Integrable.of_bound (aemeasurable_const.mul (P.minimum_meas hx)).neg.exp.aestronglyMeasurable 1
    filter_upwards [P.minimum_pos hx] with ω hw
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hs.le hw)
  have hi' : Integrable (f*g) (P.law x) := by
    apply hi.mul_bdd (hm.mono P.whole_sub le_rfl).aestronglyMeasurable (c := 1)
    filter_upwards [P.offset_nonneg hx] with ω hw
    unfold g
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg ht hw)
  have h := condExp_mul_of_stronglyMeasurable_right hm.stronglyMeasurable hi' hi
  simp_rw [neg_add,exp_add]
  change (∫ ω, (f*g) ω ∂P.law x) = _
  rw [← integral_condExp P.whole_sub,← P.offset_law hy,integral_map
    (offset_seen.mono P.whole_sub le_rfl).aemeasurable (by fun_prop),
    ← P.ratio_change hx hy (measurable_const.mul offset_seen).exp,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h,P.minimum_comparison hx hs] with ω hw he
  rw [hw,Pi.mul_apply]
  unfold f g
  rw [he,mul_assoc,← exp_add,show (y-x)*observedOffset ω + -(t*observedOffset ω) =
    (y-x-t)*observedOffset ω by ring]
  ring

assert_kernel_only Process.minimum_mixed
end TetraStereo.Engine.RingSaddle.Wiener
