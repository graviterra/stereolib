import TetraStereo.Combinatorics.UniversalMolClarSamplingErasure

/-! # Optimal randomized decision on the complete transcript, with equal priors -/
namespace TetraStereo.Clar.Sampling
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {Y : Type*} [Fintype Y] {p : Y → ℝ} {j n : ℕ} {w : Y → ℂ} {μ : ℂ} {K : ℝ}
variable {q α : Y → ℝ}

def test (α : Y → ℝ) := ∀ z, 0 ≤ α z ∧ α z ≤ 1
def errorRate (p q α : Y → ℝ) :=
  (∑ z, (p z * (1 - α z) + q z * α z)) / 2

def better (p q : Y → ℝ) (z : Y) : ℝ := if q z ≤ p z then 1 else 0
def optimum (p q : Y → ℝ) (x : ℝ) :=
  (∀ α, test α → x ≤ errorRate p q α) ∧
  (test (better p q) ∧ errorRate p q (better p q) = x)

theorem decide_pair (p q : Y → ℝ) : optimum p q (shared p q / 2) := by
  refine ⟨fun a t => ?_,fun z => ?_,?_⟩
  · rw [errorRate,shared]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine sum_le_sum fun z _ => ?_
    have h := mul_le_mul_of_nonneg_right (min_le_left (p z) (q z)) (sub_nonneg.mpr (t z).2)
    have k := mul_le_mul_of_nonneg_right (min_le_right (p z) (q z)) (t z).1
    nlinarith only [h,k]
  · unfold better;split <;> norm_num
  unfold errorRate shared
  apply congrArg (· / (2:ℝ))
  apply sum_congr rfl
  intro z _
  unfold better
  split
  next h => simp [min_eq_right h]
  next h => simp [min_eq_left (le_of_not_ge h)]

theorem optimal_transcript (h : Law p) (g : Law q) (a : erases p q) (n : ℕ) :
    optimum (iid p n) (iid q n) ((shared p q)^n / 2) := by
  rw [←tensor_shared h g a]
  exact decide_pair _ _

assert_kernel_only optimal_transcript
end
end TetraStereo.Clar.Sampling
