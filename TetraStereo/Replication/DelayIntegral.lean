import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Clearing the denominators of a finite cover

Multiplying the rational solution by the product of its denominators
gives natural multiplicities and the same positive total at every row.
-/
namespace Replication.GraphMargin.DelayCover
open Finset

theorem integer_solution {J K : Type*} (s : Finset K) (g : J → K → ℕ) (a : K → ℚ)
    (ha : ∀ k ∈ s, 0 ≤ a k) (eq : ∀ j, ∑ k ∈ s, (g j k : ℚ) * a k = 1) :
    ∃ (b : K → ℕ) (m : ℕ), 0 < m ∧ ∀ j, ∑ k ∈ s, g j k * b k = m := by
  classical
  let d := fun k => (a k).den
  let m := ∏ k ∈ s, d k
  let b := fun k => (a k).num.toNat * ∏ t ∈ s.erase k, d t
  have scale (k : K) (hk : k ∈ s) : (b k : ℚ) = a k * m := by
    have hn : ((a k).num.toNat : ℚ) = ((a k).num : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr (ha k hk))]
    unfold b
    rw [Nat.cast_mul, hn, ← Rat.mul_den_eq_num, mul_assoc, ← Nat.cast_mul]
    rw [show (a k).den * (∏ t ∈ s.erase k, d t) = m from mul_prod_erase s d hk]
  refine ⟨b,m,prod_pos (fun k _ => (a k).den_pos),fun j => ?_⟩
  apply Nat.cast_injective (R := ℚ)
  calc
    _ = (∑ k ∈ s, (g j k : ℚ) * a k) * m := by
      rw [Nat.cast_sum,sum_mul]
      exact sum_congr rfl fun k hk => by rw [Nat.cast_mul,scale k hk,mul_assoc]
    _ = (m : ℚ) := by rw [eq j,one_mul]

#print axioms integer_solution
end Replication.GraphMargin.DelayCover
