import TetraStereo.Combinatorics.FourLawRUPowers
import TetraStereo.Combinatorics.FourLawRUBridge

/-! Finite-field interpolation distinguishes sets from their first p powers. -/
namespace TetraStereo.Four.Completion
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}

theorem test_at (A : Finset (ZMod p)) (t : ZMod p) :
    (if t ∈ A then (1:ZMod p) else 0) = (A.card : ZMod p) - ∑ a ∈ A, (a-t)^(p-1) := by
  have h : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have e : (A.card : ZMod p) = ∑ _a ∈ A, (1:ZMod p) := by simp
  rw [e,← sum_sub_distrib]
  symm
  calc
    _ = ∑ a ∈ A, if a = t then (1:ZMod p) else 0 := by
      apply sum_congr rfl
      intro a _
      by_cases z : a = t
      · simp [z,zero_pow h.ne']
      rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr z),if_neg z,sub_self]
    _ = _ := by simp

theorem translate_sum (A : Finset (ZMod p)) (t : ZMod p) (n : ℕ) :
    ∑ a ∈ A, (a-t)^n =
      ∑ j ∈ range (n+1), M A j * (-t)^(n-j) * (n.choose j : ZMod p) := by
  simp only [sub_eq_add_neg,add_pow,M,sum_mul]
  rw [sum_comm]

theorem sets_equal (h : ∀ n ≤ p-1, M A n = M B n) : A = B := by
  have e := h 0 (Nat.zero_le _)
  rw [zero_M,zero_M] at e
  ext t
  have f : ∑ a ∈ A, (a-t)^(p-1) = ∑ a ∈ B, (a-t)^(p-1) := by
    rw [translate_sum,translate_sum]
    apply sum_congr rfl
    intro j hj
    rw [h j (Nat.le_of_lt_succ (mem_range.mp hj))]
  have k : (if t ∈ A then (1:ZMod p) else 0) = (if t ∈ B then 1 else 0) := by
    rw [test_at,test_at,e,f]
  by_cases a : t ∈ A <;> by_cases b : t ∈ B <;> simp_all

assert_kernel_only sets_equal
end
end TetraStereo.Four.Completion
