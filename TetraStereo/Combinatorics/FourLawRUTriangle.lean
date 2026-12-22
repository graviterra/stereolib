import TetraStereo.Combinatorics.FourLawRUMoment

/-! Recover ordinary powers recursively from pair differences and midpoints. -/
namespace TetraStereo.Four.Completion
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {F : Type} [Field F]

def M (A : Finset F) (n : ℕ) := ∑ a ∈ A, a^n

def half (A : Finset F) (i l : ℕ) :=
  ∑ a ∈ A, ∑ b ∈ A, (a-b)^(2*i) * a^l

theorem zero_half (A : Finset F) (i : ℕ) : U A i 0 = half A i 0 := by
  simp [U,half,sum_product]

theorem first_half (A : Finset F) (i : ℕ) : U A i 1 = 2 * half A i 1 := by
  have flip (a b : F) : (b-a)^(2*i) = (a-b)^(2*i) := by
    rw [pow_mul,pow_mul,sub_sq_comm]
  simp only [U,half,sum_product,pow_one,mul_add,sum_add_distrib]
  conv_rhs => rw [two_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [flip a b]

theorem half_exp (A : Finset F) (i l : ℕ) :
    half A i l = ∑ j ∈ range (2*i+1),
      (-1:F)^j * (↑((2*i).choose j) : F) * M A j * M A (2*i-j+l) := by
  have diff (a b : F) : (a-b)^(2*i) =
      ∑ j ∈ range (2*i+1), (-b)^j * a^(2*i-j) * ((2*i).choose j : F) := by
    rw [sub_eq_add_neg,add_comm,add_pow]
  simp only [half,diff,sum_mul]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [M,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_mul]
  apply sum_congr rfl
  intro b _
  rw [neg_pow,pow_add]
  ring

theorem zero_M (A : Finset F) : M A 0 = (A.card : F) := by simp [M]

assert_kernel_only first_half
assert_kernel_only half_exp
end
end TetraStereo.Four.Completion
