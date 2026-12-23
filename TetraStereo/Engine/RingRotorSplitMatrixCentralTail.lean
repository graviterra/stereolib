import TetraStereo.Engine.RingRotorSplitMatrixCentralBlocks

/-! # Uniform second moments for all standardized blocks -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K : ℝ}

namespace WalkLaw
variable (h : WalkLaw μ X K)
include h

theorem block_var (m n : ℕ) (j : Fin m) :
    let Y := fun ω => blocks X (variance (X 0) μ) m n ω j
    MemLp Y 2 μ ∧ (∫ ω, Y ω ∂μ) = 0 ∧ variance Y μ ≤ 1 := by
  let U (i : Fin n) := X (index (j,i))
  let T := ∑ i, U i
  let v := variance (X 0) μ
  have hu (i : Fin n) : MemLp (U i) 2 μ := h.lp _
  have ht : MemLp T 2 μ := memLp_finset_sum' _ fun i _ => hu i
  have hz : (∫ ω, T ω ∂μ) = 0 := by
    simp only [T, Finset.sum_apply]
    rw [integral_finset_sum _ (fun i _ => (hu i).integrable (by norm_num))]
    exact Finset.sum_eq_zero fun i _ => (h.same _).integral_eq.trans h.center
  have hv : variance T μ = n * v := by
    rw [show T = ∑ i, U i from rfl,IndepFun.variance_sum (fun i _ => hu i)]
    · simp only [v,U,fun i => (h.same i).variance_eq, Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
    intro i _ k _ hik
    exact h.independent.indepFun (fun he => hik (congrArg Prod.snd (index_injective he)))
  have he : (fun ω => blocks X v m n ω j) = fun ω => (√(n*v))⁻¹ * T ω := by
    funext ω
    simp only [block_sum,T, U, Finset.sum_apply,div_eq_inv_mul]
  change MemLp (fun ω => blocks X v m n ω j) 2 μ ∧
    (∫ ω, blocks X v m n ω j ∂μ) = 0 ∧ variance (fun ω => blocks X v m n ω j) μ ≤ 1
  rw [he]
  refine ⟨ht.const_mul _,?_,?_⟩
  · rw [integral_const_mul,hz,mul_zero]
  · have hp : 0 < v := h.positive
    rw [variance_const_mul,hv,inv_pow,sq_sqrt (by positivity)]
    by_cases hn : n = 0
    · simp [hn]
    rw [inv_mul_cancel₀ (by positivity)]

theorem block_tail (m n : ℕ) (j : Fin m) {R : ℝ} (hr : 0 < R) :
    (h.blockLaw m n : Measure (Fin m → ℝ)) {x | R ≤ |x j|} ≤ ENNReal.ofReal (1/R^2) := by
  obtain ⟨hi,hz,hv⟩ := h.block_var m n j
  have he := meas_ge_le_variance_div_sq hi hr
  rw [hz] at he
  simp only [sub_zero] at he
  change (μ.map (blocks X (variance (X 0) μ) m n)) _ ≤ _
  rw [Measure.map_apply (h.blocks_meas ..)
    (measurableSet_le measurable_const (measurable_pi_apply j).abs)]
  exact he.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _)))

assert_kernel_only block_var
assert_kernel_only block_tail
end WalkLaw
end TetraStereo.Engine.RingSaddle.Width
