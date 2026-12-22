import TetraStereo.Combinatorics.FourLawRUCross
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-! Rank bounds and completion for four-mark moment blocks. -/
namespace TetraStereo.Four.Completion
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {F I J : Type} [Field F]

def U (A : Finset F) (i l : ℕ) : F :=
  ∑ z ∈ A ×ˢ A, (z.1 - z.2)^(2*i) * (z.1 + z.2)^l

def entry (A : Finset F) (r i j : ℕ) : F :=
  ∑ z ∈ A ×ˢ A, ∑ w ∈ A ×ˢ A,
    (z.1-z.2)^(2*i) * (w.1-w.2)^(2*j) * ((z.1+z.2)-(w.1+w.2))^(2*r)

def coef (F : Type) [Field F] (r l : ℕ) : F :=
  (-1 : F)^(2*r-l) * ((2*r).choose l : F)

theorem expansion (A : Finset F) (r i j : ℕ) :
    entry A r i j =
      ∑ l ∈ range (2*r+1), U A i l * (coef F r l * U A j (2*r-l)) := by
  have e (a b : F) : (a-b)^(2*r) =
      ∑ l ∈ range (2*r+1), a^l * (-b)^(2*r-l) * ((2*r).choose l : F) := by
    rw [sub_eq_add_neg,add_pow]
  simp only [entry,e,mul_sum]
  conv_lhs =>
    arg 2
    ext z
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  simp only [U,coef,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro w _
  rw [neg_pow]
  ring

def window (r : ℕ) (left right : Bool) : Finset ℕ :=
  Icc (if left then 1 else 0) (if right then 2*r-1 else 2*r)

theorem window_size {r : ℕ} (hr : 0 < r) (a b : Bool) :
    (window r a b).card = 2*r+1 - a.toNat - b.toNat := by
  cases a <;> cases b <;> simp [window]
  omega

variable {r : ℕ} {left right : Bool} {i : I → ℕ} {j : J → ℕ}

def block (A : Finset F) (r : ℕ) (i : I → ℕ) (j : J → ℕ) : Matrix I J F :=
  Matrix.of (fun a b => entry A r (i a) (j b))

theorem factor_block (A : Finset F) (hr : 0 < r)
    (hl : left = true → ∀ a, U A (i a) 0 = 0)
    (hv : right = true → ∀ b, U A (j b) 0 = 0) :
    Factors (window r left right) (block A r i j) := by
  refine ⟨Matrix.of (fun a l => U A (i a) l.val),
    Matrix.of (fun l b => coef F r l.val * U A (j b) (2*r-l.val)),?_⟩
  ext a b
  rw [Matrix.mul_apply]
  simp only [block,Matrix.of_apply,expansion]
  rw [← sum_subset (s₁ := window r left right) (s₂ := range (2*r+1)) ?_ ?_,← sum_attach]
  · rfl
  · intro l h
    simp only [window,mem_Icc] at h
    rw [mem_range]
    split at h <;> split at h <;> omega
  · intro l h miss
    rw [mem_range] at h
    simp only [window,mem_Icc] at miss
    by_cases z : l = 0
    · have e : left = true := by split at miss <;> split at miss <;> omega
      rw [z,hl e,zero_mul]
    have e : right = true := by split at miss <;> split at miss <;> omega
    have k : 2*r-l = 0 := by rw [if_pos e] at miss; split at miss <;> omega
    rw [k,hv e,mul_zero,mul_zero]

assert_kernel_only factor_block
assert_kernel_only window_size
end
end TetraStereo.Four.Completion
