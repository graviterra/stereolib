import TetraStereo.Engine.RingRotorSplitMatrixPhysical

/-! # Concentration of weighted scores under a uniform variance bound -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {C : ℝ}


def total (w : ℕ → ℝ) (N : ℕ) := ∑ j ∈ range N, w j
def score (X : ℕ → Ω → ℝ) (w : ℕ → ℝ) (N : ℕ) (u : Ω) :=
  (∑ j ∈ range N, X j u) / total w N

def centered (μ : Measure Ω) (X : ℕ → Ω → ℝ) (w : ℕ → ℝ) (N : ℕ) (u : Ω) :=
  score X w N u - ∫ v, score X w N v ∂μ

structure Bounds (μ : Measure Ω) (X : ℕ → Ω → ℝ) (w : ℕ → ℝ) (C : ℝ) : Prop where
  ltwo : ∀ n, MemLp (X n) 2 μ
  hi : iIndepFun X μ
  variance_le : ∀ n, variance (X n) μ ≤ C * w n

variable (h : Bounds μ X w C)
include h

omit [IsProbabilityMeasure μ] in
theorem Bounds.moments (N : ℕ) : MemLp (score X w N) 2 μ ∧
    variance (score X w N) μ ≤ C / total w N := by
  have he : score X w N = (fun u => (total w N)⁻¹ * (∑ j ∈ range N, X j) u) := by
    ext u
    simp [score,div_eq_inv_mul]
  rw [he]
  constructor
  · simpa only [sum_apply] using
      (memLp_finset_sum (range N) (f := X) (fun i _ => h.ltwo i)).const_mul (total w N)⁻¹
  rw [variance_const_mul,IndepFun.variance_sum (X := X) (s := range N) (fun i _ => h.ltwo i)
    (fun _ _ _ _ hij => h.hi.indepFun hij)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => h.variance_le j) (sq_nonneg _)).trans_eq ?_
  rw [← mul_sum,← total]
  by_cases ht : total w N = 0
  · simp [ht]
  field_simp

theorem Bounds.vanishes (hw : ∀ n, 0 < w n) (hd : ¬Summable w) :
    TendstoInMeasure μ (centered μ X w) atTop (fun _ => 0) := by
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => (hw n).le).mp hd
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  have hs := ((tendsto_const_nhds (x := C)).div_atTop ht).div_const (ε^2)
  rw [zero_div] at hs
  have he := ENNReal.tendsto_ofReal hs
  rw [ENNReal.ofReal_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => zero_le _) fun n => ?_
  obtain ⟨hX,hv⟩ := h.moments n
  simp only [Real.dist_eq,sub_zero,centered]
  exact (meas_ge_le_variance_div_sq hX hε).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _)))

assert_kernel_only Bounds.moments
assert_kernel_only Bounds.vanishes
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
