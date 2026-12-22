import TetraStereo.Engine.RingRotorSplitStorageMixed

/-! # Compact coefficient bounds give admissible budgets for mixed storage -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

variable {ι : Type*} [Fintype ι] {S : Schedule ι}

/-- Finite-dimensional norms on the rows are the sup norm. The singularity
test needs openness of each frame map but no quantitative inverse bound. -/
structure CompactSteps (S : Schedule ι) where
  regular : S.Regular
  lo : ℝ
  hi : ℝ
  hlo : 0 < lo
  hhi : 0 < hi
  a : ∀ n, S.a n ∈ Icc lo hi
  b : ∀ n, S.b n ∈ Icc lo hi
  σ : ∀ i n, S.noise i n ∈ Icc lo hi
  α : ∀ i n, S.decay i n ∈ Icc (0:ℝ) 1
  lip : ∀ n x y, ‖frame S n x - frame S n y‖ ≤ hi * ‖x - y‖
  opened : ∀ n, IsOpenMap (frame S n)

namespace CompactSteps
variable (H : CompactSteps S)
include H

lemma step (n : ℕ) : 0 < S.a n := H.hlo.trans_le (H.a n).1

lemma second (n : ℕ) : 0 < S.b n := H.hlo.trans_le (H.b n).1

lemma bound_size (i : ι) (n : ℕ) :
    |size S i n| ∈ Icc (H.lo*H.lo) (H.hi*H.hi) := by
  have h := H.hlo
  have h' := H.second (n+1)
  have h'' := h.trans_le (H.σ i (n+1)).1
  rw [size,abs_of_pos (mul_pos h' h'')]
  exact ⟨mul_le_mul (H.b _).1 (H.σ _ _).1 h.le h'.le,
    mul_le_mul (H.b _).2 (H.σ _ _).2 h''.le H.hhi.le⟩

lemma bound_damp (i : ι) (n : ℕ) : damp S i n ∈ Icc 0 (H.hi/H.lo) := by
  have hx := H.second (n+1)
  have hy := H.α i (n+1)
  refine ⟨div_nonneg (mul_nonneg hx.le hy.1) (H.step _).le,?_⟩
  exact div_le_div₀ H.hhi.le ((mul_le_of_le_one_right hx.le hy.2).trans (H.b _).2)
    H.hlo (H.a _).1

lemma ratio (n : ℕ) :
    |scale S (n+2)| ≤ H.hi/H.lo * |scale S (n+1)| := by
  rw [show scale S (n+2) = scale S (n+1) * -(S.a (n+2)/S.b (n+1))
      from Finset.prod_range_succ _ _,abs_mul,abs_neg,
      abs_of_pos (div_pos (H.step _) (H.second _)),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ H.hhi.le (H.a _).2 H.hlo (H.b _).1) (abs_nonneg _)

lemma charge (i : ι) (n : ℕ) :
    |1 + damp S i n| ≤ ((1+H.hi/H.lo)/(H.lo*H.lo)) * |size S i n| := by
  have h := H.bound_damp i n
  have hl := H.hlo
  have hu := H.hhi
  rw [abs_of_nonneg (add_nonneg zero_le_one h.1)]
  calc
    _ ≤ 1+H.hi/H.lo := by linarith [h.2]
    _ = (1+H.hi/H.lo)/(H.lo*H.lo)*(H.lo*H.lo) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.bound_size i n).1 (by positivity)

assert_kernel_only bound_size
assert_kernel_only ratio
assert_kernel_only charge
end CompactSteps
end TetraStereo.Engine.RingSaddle.Split.Storage
