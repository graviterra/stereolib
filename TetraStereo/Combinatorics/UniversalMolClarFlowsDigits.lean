import TetraStereo.Combinatorics.UniversalMolClarFlowsDouble

/-! # One additive check enforces every degree constraint

The target has all digits equal to q in radix q+1. A word with
only q n unit contributions cannot attain it through any carry,
since every carry lowers the total number of units.
-/
namespace TetraStereo.Clar.Flows
open Finset Equiv

variable {n q : ℕ}

theorem split_digits (b : ℕ) (a : Fin (n+1) → ℕ) :
    (∑ i, a i * b^i.val) = a 0 + b * ∑ i : Fin n, a i.succ * b^i.val := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem radix_total (q n : ℕ) : q * (∑ i : Fin n, (q+1)^i.val) + 1 = (q+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ,pow_succ,← ih]
    simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,← Finset.sum_mul]
    ring

theorem carry (hq : 1 ≤ q) (a : Fin n → ℕ) (u : ℕ)
    (eq : u + (∑ i, a i * (q+1)^i.val) + 1 = (q+1)^n)
    (le : u + (∑ i, a i) ≤ q*n) :
    u + (∑ i, a i) = q*n ∧ (u = 0 → ∀ i, a i = q) := by
  induction n generalizing u with
  | zero => simp at le;exact ⟨by simp [le],fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    let t (i : Fin n) := a i.succ
    let v := ∑ i, t i * (q+1)^i.val
    rw [split_digits,pow_succ'] at eq
    change u + (a 0 + (q+1)*v) + 1 = (q+1)*(q+1)^n at eq
    have lt : v < (q+1)^n := by
      by_contra! ge
      have := Nat.mul_le_mul_left (q+1) ge
      omega
    let c := (q+1)^n - (v+1)
    have tailEq : c + v + 1 = (q+1)^n := by unfold c;omega
    have digit : u + a 0 = q + (q+1)*c := by
      have e := congrArg (fun z => (q+1)*z) tailEq
      simp only [mul_add,mul_one] at e
      omega
    rw [Fin.sum_univ_succ,Nat.mul_succ] at le ⊢
    change u + (a 0 + ∑ i, t i) ≤ q*n + q at le
    have small : c + (∑ i, t i) ≤ q*n := by
      have g : c ≤ (q+1)*c := Nat.le_mul_of_pos_left c (by omega)
      omega
    obtain ⟨sumEq,allEq⟩ := ih t c tailEq small
    have z : c = 0 := by
      by_contra! nz
      have m := Nat.mul_lt_mul_of_pos_right (show 1 < q+1 by omega) (Nat.pos_of_ne_zero nz)
      rw [one_mul] at m
      omega
    rw [z,mul_zero] at digit
    constructor
    · change u + (a 0 + ∑ i, t i) = q*n + q
      omega
    intro e i
    cases i using Fin.cases with
    | zero => omega
    | succ i => exact allEq z i

theorem no_carries (hq : 1 ≤ q) (a : Fin n → ℕ)
    (eq : (∑ i, a i * (q+1)^i.val) = q * ∑ i : Fin n, (q+1)^i.val)
    (le : (∑ i, a i) ≤ q*n) : ∀ i, a i = q :=
  (carry hq a 0 (by rw [zero_add,eq,radix_total]) (by rwa [zero_add])).2 rfl

assert_kernel_only no_carries
end TetraStereo.Clar.Flows
