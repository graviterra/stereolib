import TetraStereo.Engine.RingRotorSplitWienerProductCurve
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# One-dimensional Laplace uniqueness for weighted tests

For nonnegative variables, integer Laplace parameters give the moments
of a variable in the unit interval. Bernstein approximation then identifies
the two finite measures obtained from nonnegative weights.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {C : ℝ}

omit [IsProbabilityMeasure μ] in
theorem compact_power_eq {ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Ω → ℝ} (hm : AEMeasurable X μ) (hn : AEMeasurable X ν)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Icc (0:ℝ) 1) (hd : ∀ᵐ ω ∂ν, X ω ∈ Icc (0:ℝ) 1)
    (hp : ∀ n : ℕ, (∫ ω, X ω ^ n ∂μ) = ∫ ω, X ω ^ n ∂ν) :
    μ.map X = ν.map X := by
  have hi {ρ : Measure Ω} [IsFiniteMeasure ρ] (hx : AEMeasurable X ρ)
      (hh : ∀ᵐ ω ∂ρ, X ω ∈ Icc (0:ℝ) 1) (n : ℕ) :
      Integrable (fun ω => X ω ^ n) ρ := by
    apply Integrable.of_bound (hx.pow_const n).aestronglyMeasurable 1
    filter_upwards [hh] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hw.1 _)]
    exact pow_le_one₀ hw.1 hw.2
  have poly (p : Polynomial ℝ) : Integrable (fun ω => p.eval (X ω)) μ ∧
      Integrable (fun ω => p.eval (X ω)) ν ∧
      (∫ ω, p.eval (X ω) ∂μ) = ∫ ω, p.eval (X ω) ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q i j =>
      simp only [Polynomial.eval_add,integral_add i.1 j.1,integral_add i.2.1 j.2.1,i.2.2,j.2.2]
      exact ⟨i.1.add j.1,i.2.1.add j.2.1,trivial⟩
    | monomial n a =>
      simp only [Polynomial.eval_monomial,integral_const_mul,hp]
      exact ⟨(hi hm hb n).const_mul a,(hi hn hd n).const_mul a,trivial⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf := f.continuous.measurable
  rw [integral_map hm hf.aestronglyMeasurable,integral_map hn hf.aestronglyMeasurable]
  apply eq_of_abs_sub_le_all
  intro ε he
  let δ := ε/(μ.real univ + ν.real univ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : δ*(μ.real univ + ν.real univ + 1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn δ hδ
  have aux {ρ : Measure Ω} [IsFiniteMeasure ρ] (hx : AEMeasurable X ρ)
      (hh : ∀ᵐ ω ∂ρ, X ω ∈ Icc (0:ℝ) 1) (hi : Integrable (fun ω => p.eval (X ω)) ρ) :
      |(∫ ω, p.eval (X ω) ∂ρ) - ∫ ω, f (X ω) ∂ρ| ≤ δ * ρ.real univ := by
    have hfi : Integrable (fun ω => f (X ω)) ρ :=
      Integrable.of_bound (hf.comp_aemeasurable hx).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    rw [← integral_sub hi hfi,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hh] with ω hw
    rw [Real.norm_eq_abs]
    exact (hp' _ hw).le
  have ha := abs_le.mp (aux hm hb (poly p).1)
  have hz := abs_le.mp (aux hn hd (poly p).2.1)
  rw [(poly p).2.2] at ha
  exact abs_le.mpr ⟨by linarith only [ha.2,hz.1,hδ,heq],by linarith only [ha.1,hz.2,hδ,heq]⟩

assert_kernel_only compact_power_eq
end TetraStereo.Engine.RingSaddle.Wiener
