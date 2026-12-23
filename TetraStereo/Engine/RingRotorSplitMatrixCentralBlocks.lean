import TetraStereo.Engine.RingRotorSplitWidthMoments
import TetraStereo.Engine.RingRotorSplitMatrixAnchorTight
import TetraStereo.Engine.RingRotorSplitLaunchNewGaussian

/-! # Standardized disjoint blocks of the centered walk -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K : ℝ}

def blocks (X : ℕ → Ω → ℝ) (v : ℝ) (m n : ℕ) (ω : Ω) (j : Fin m) :=
  (walk X ((j.val+1)*n) ω - walk X (j.val*n) ω)/√(n*v)

def index {m n : ℕ} (a : Fin m × Fin n) : ℕ := a.1.val * n + a.2.val

theorem index_injective {m n : ℕ} : Function.Injective (index (m := m) (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change i.val*n + j.val = k.val*n + l.val at h
  have h₁ : i.val = k.val := by
    rcases lt_trichotomy i.val k.val with hl|hl|hl
    · have hx : (i.val+1)*n ≤ k.val*n := Nat.mul_le_mul_right n hl
      rw [add_one_mul] at hx
      omega
    · exact hl
    · have hx : (k.val+1)*n ≤ i.val*n := Nat.mul_le_mul_right n hl
      rw [add_one_mul] at hx
      omega
  exact Prod.ext (Fin.ext h₁) (Fin.ext (by simp only; rw [h₁] at h; omega))

omit [MeasurableSpace Ω] in
theorem block_sum (X : ℕ → Ω → ℝ) (v : ℝ) (m n : ℕ) (ω : Ω) (j : Fin m) :
    blocks X v m n ω j =
      (∑ i : Fin n, X (index (j,i)) ω) / √(n*v) := by
  rw [blocks,walk,walk,add_one_mul,Finset.sum_range_add,add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range]
  rfl

namespace WalkLaw
variable (h : WalkLaw μ X K)

include h in
omit [IsProbabilityMeasure μ] in
theorem blocks_meas (v : ℝ) (m n : ℕ) : Measurable (blocks X v m n) := by
  apply measurable_pi_lambda
  intro j
  simp only [block_sum]
  exact (Finset.measurable_fun_sum _ (fun i _ => h.meas _)).div_const _

def blockLaw (h : WalkLaw μ X K) (m n : ℕ) : ProbabilityMeasure (Fin m → ℝ) :=
  ⟨μ.map (blocks X (variance (X 0) μ) m n), Measure.isProbabilityMeasure_map
    (h.blocks_meas _ m n).aemeasurable⟩

include h in
theorem lp (i : ℕ) : MemLp (X i) 2 μ := by
  apply (h.same i).symm.memLp_snd
  exact MemLp.of_bound (h.meas 0).aestronglyMeasurable K
    (by simpa only [Real.norm_eq_abs] using h.support)

assert_kernel_only blocks_meas
assert_kernel_only lp
end WalkLaw
assert_kernel_only index_injective
assert_kernel_only block_sum
end TetraStereo.Engine.RingSaddle.Width
