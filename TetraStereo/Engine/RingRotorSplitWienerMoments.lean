import TetraStereo.Engine.RingRotorSplitWienerEarlyClosed
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Moment uniqueness after exponentiating negative waiting times
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {c d : ℝ}


theorem compact_moments {A D : Set Ω} {X : Ω → ℝ} (hm : Measurable X)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Icc (0:ℝ) 1)
    (hp : ∀ n : ℕ, (∫ ω in A, X ω ^ n ∂μ) = ∫ ω in D, X ω ^ n ∂μ) :
    (μ.restrict A).map X = (μ.restrict D).map X := by
  have hi (n : ℕ) : Integrable (fun ω => X ω ^ n) μ := by
    apply Integrable.of_bound (hm.pow_const n).aestronglyMeasurable 1
    filter_upwards [hb] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hw.1 _)]
    exact pow_le_one₀ hw.1 hw.2
  have poly (p : Polynomial ℝ) : Integrable (fun ω => p.eval (X ω)) μ ∧
      (∫ ω in A, p.eval (X ω) ∂μ) = ∫ ω in D, p.eval (X ω) ∂μ := by
    induction p using Polynomial.induction_on' with
    | add p q i j =>
      simp only [Polynomial.eval_add,integral_add i.1.integrableOn j.1.integrableOn,i.2,j.2]
      exact ⟨i.1.add j.1,trivial⟩
    | monomial n a =>
      simp only [Polynomial.eval_monomial,integral_const_mul,hp]
      exact ⟨(hi n).const_mul a,trivial⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf := f.continuous.measurable
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  apply eq_of_abs_sub_le_all
  intro ε he
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn
    (ε/2) (by positivity)
  have hfi : Integrable (fun ω => f (X ω)) μ :=
    Integrable.of_bound (hf.comp hm).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have aux (S : Set Ω) : |(∫ ω in S, p.eval (X ω) ∂μ) - ∫ ω in S, f (X ω) ∂μ| ≤ ε/2 := by
    rw [← integral_sub (poly p).1.integrableOn hfi.integrableOn,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε/2) ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae hb] with ω hw
      rw [Real.norm_eq_abs]
      exact (hp' _ hw).le
    · exact mul_le_of_le_one_right (by positivity) (by
        rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have ha := abs_le.mp (aux A)
  rw [(poly p).2] at ha
  exact abs_le.mpr ⟨by linarith only [ha.2,(abs_le.mp (aux D)).1],by linarith only [ha.1,(abs_le.mp (aux D)).2]⟩

assert_kernel_only compact_moments
end TetraStereo.Engine.RingSaddle.Wiener
