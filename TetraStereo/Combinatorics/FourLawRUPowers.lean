import TetraStereo.Combinatorics.FourLawRUTriangle
import Mathlib.Tactic.LinearCombination

namespace TetraStereo.Four.Completion
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {A B : Finset F}

theorem odd_delta (i : ℕ) (ih : ∀ m < 2*i+1, M A m = M B m) :
    half A i 1 - half B i 1 = M A 0 * (M A (2*i+1) - M B (2*i+1)) := by
  rw [half_exp,half_exp,← sum_sub_distrib,sum_eq_single 0]
  · simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,tsub_zero]
    rw [← ih 0 (by omega),mul_sub]
  · intro j hj hn
    rw [mem_range] at hj
    rw [ih j hj, ih (2*i-j+1) (by omega),sub_self]
  · simp

theorem even_delta (i : ℕ) (hi : 0 < 2*i) (ih : ∀ m < 2*i, M A m = M B m) :
    half A i 0 - half B i 0 = 2 * M A 0 * (M A (2*i) - M B (2*i)) := by
  rw [half_exp,half_exp,← sum_sub_distrib,sum_range_succ,sum_eq_single 0]
  · simp only [pow_zero,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,one_mul,
      tsub_zero,Nat.sub_self,add_zero,pow_mul,neg_one_sq,one_pow]
    rw [← ih 0 hi]
    ring
  · intro j hj hn
    rw [mem_range] at hj
    rw [ih j hj, ih (2*i-j+0) (by omega),sub_self]
  · simp [hi]

theorem powers_equal (two : (2:F) ≠ 0) (size : M A 0 = M B 0) (nz : M A 0 ≠ 0)
    {k : ℕ} (even : ∀ i ≤ k, U A i 0 = U B i 0)
    (odd : ∀ i ≤ k, U A i 1 = U B i 1) (n : ℕ) (hn : n ≤ 2*k) :
    M A n = M B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · exact z.symm ▸ size
    rcases Nat.even_or_odd n with ⟨i,hi⟩|⟨i,hi⟩
    · rw [← two_mul] at hi
      subst n
      have e := even i (by omega)
      rw [zero_half,zero_half] at e
      have h := even_delta (A := A) (B := B) i (by omega) (fun j hj => ih j hj (by omega))
      rw [e,sub_self] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero two nz))
    · subst n
      have e := odd i (by omega)
      rw [first_half,first_half] at e
      have h := odd_delta (A := A) (B := B) i (fun j hj => ih j hj (by omega))
      rw [mul_left_cancel₀ two e,sub_self] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left nz)

assert_kernel_only powers_equal
end
end TetraStereo.Four.Completion
