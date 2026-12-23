import TetraStereo.Engine.RingRotorSplitMatrixCentralGrowth
import Mathlib.Probability.Independence.Integration

/-! # Joint characteristic function of all disjoint blocks -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K : ℝ}

namespace WalkLaw

theorem wave_sum {ι : Type} [Fintype ι] (s : ℝ) (X : ι → ℝ) :
    wave s (∑ i, X i) = ∏ i, wave s (X i) := by
  simp only [wave,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,Complex.exp_sum]

theorem wave_mul (s x : ℝ) : wave 1 (s*x) = wave s x := by
  simp [wave]

theorem array {m n : ℕ} (v : ℝ) (a : Fin m → ℝ) (x : ℕ → ℝ) :
    wave 1 (∑ j, a j * ((∑ i : Fin n, x (index (j,i))) / √(n*v))) =
      ∏ p : Fin m × Fin n, wave (freq (a p.1) v n) (x (index p)) := by
  rw [wave_sum,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [wave_mul, show wave (a j) ((∑ i : Fin n, x (index (j,i))) / √(n*v)) =
    wave (freq (a j) v n) (∑ i : Fin n, x (index (j,i))) by
      unfold freq wave
      push_cast
      ring_nf, wave_sum]

omit [IsProbabilityMeasure μ] in
theorem factor (h : WalkLaw μ X K) (a : ℝ) (i : ℕ) :
    (∫ ω, wave a (X i ω) ∂μ) = charFun (μ.map (X 0)) a := by
  rw [← (h.same i).map_eq,charFun_apply_real,
    integral_map (h.meas i).aemeasurable (by fun_prop)]
  rfl

omit [IsProbabilityMeasure μ] in
theorem product (h : WalkLaw μ X K) (m n : ℕ) (a : Fin m → ℝ) :
    (∫ ω, wave 1 (∑ j, a j * blocks X (variance (X 0) μ) m n ω j) ∂μ) =
      ∏ j, charFun (μ.map (X 0)) (freq (a j) (variance (X 0) μ) n) ^ n := by
  let v := variance (X 0) μ
  let f (p : Fin m × Fin n) := wave (freq (a p.1) v n)
  have hi : iIndepFun (fun p : Fin m × Fin n => X (index p)) μ :=
    h.independent.precomp index_injective
  have he (ω) : wave 1 (∑ j, a j * blocks X v m n ω j) =
      ∏ p : Fin m × Fin n, f p (X (index p) ω) := by
    simp only [block_sum]
    exact array v a (fun i => X i ω)
  change (∫ ω, wave 1 (∑ j, a j * blocks X v m n ω j) ∂μ) = _
  simp_rw [he]
  rw [hi.integral_fun_prod_comp (f := f) (fun p => (h.meas _).aemeasurable)
    (fun _ => (show Measurable (f _) by unfold f wave; fun_prop).aestronglyMeasurable),
    Fintype.prod_prod_type]
  simp only [f, h.factor, Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

assert_kernel_only product
end WalkLaw
end TetraStereo.Engine.RingSaddle.Width
