import TetraStereo.Combinatorics.UniversalMolClarTorCostTurn

/-! # Parity-dependent order for two rank budgets

The correction rounds the real logarithmic bound down to the
parity of the number of patches. It is absent for complex rank
alone, when the real-part rank can be twice as large.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

open Ranks
variable {h r s d : ℕ}

def aligned (h s : ℕ) := if Even (h+ordinary s) then ordinary s else ordinary s-1

def depth (h r s : ℕ) := min h (min (ordinary r) (aligned h s))

def order (h r s : ℕ) := 3*h + depth h r s

theorem aligned_le (h s : ℕ) : aligned h s ≤ ordinary s := by unfold aligned;split <;> omega

theorem aligned_parity (h s : ℕ) : Even (h+aligned h s) := by
  have e : 1 ≤ ordinary s := by unfold ordinary;omega
  unfold aligned
  split
  · assumption
  · rw [Nat.even_iff] at *
    omega

theorem depth_le (h r s : ℕ) : depth h r s ≤ h := min_le_left _ _

theorem order_cases (h r s : ℕ) :
    h ≤ depth h r s ∨ r < 2^depth h r s ∨
      Even (h+depth h r s) ∧ s < 2^(depth h r s + 1) := by
  by_cases p : h ≤ depth h r s
  · exact .inl p
  right
  by_cases q : ordinary r ≤ depth h r s
  · exact .inl ((rank_cut r).trans_le (Nat.pow_le_pow_right (by decide) q))
  have e : depth h r s = aligned h s := by unfold depth at *;omega
  right
  rw [e]
  exact ⟨aligned_parity h s,(rank_cut s).trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold aligned;split <;> omega))⟩

theorem rank_fits (hr : 1 ≤ r) (l : d ≤ depth h r s) : 2^(d-1) ≤ r := by
  refine (Nat.pow_le_pow_right (by decide) ?_).trans (Nat.pow_log_le_self 2 (by omega))
  unfold depth ordinary at l
  omega

theorem real_fits (hs : 1 ≤ s) (l : d ≤ depth h r s) (o : ¬Even (h+d)) : 2^d ≤ s := by
  have e : d < ordinary s := by
    have a := aligned_le h s
    unfold depth at l
    exact lt_of_le_of_ne (by omega) fun m =>
      o (by rw [show d = aligned h s by omega];exact aligned_parity h s)
  refine (Nat.pow_le_pow_right (by decide) ?_).trans (Nat.pow_log_le_self 2 (by omega))
  unfold ordinary at e
  omega

theorem order_complex (h : ℕ) (hr : 1 ≤ r) :
    order h r (2*r) = 3*h + min h (ordinary r) := by
  have e : 2^(ordinary r) ≤ 2*r := by
    rw [ordinary,pow_add,pow_one]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have q : ordinary r < ordinary (2*r) := by
    by_contra! n
    exact (rank_cut (2*r)).not_ge ((Nat.pow_le_pow_right (by decide) n).trans e)
  unfold order depth aligned
  split <;> omega

theorem order_real (h r : ℕ) : order h r r = 3*h + min h (aligned h r) := by
  rw [order,depth,min_eq_right (aligned_le h r)]

theorem order_one (h : ℕ) : order h 1 1 = 3*h + h%2 := by
  simp only [order_real,aligned,show ordinary 1 = 1 by decide,Nat.even_iff]
  split <;> omega

theorem orders :
    order 1 1 2 = 4 ∧ order 2 1 2 = 7 ∧ order 2 1 1 = 6 ∧
      order 3 1 1 = 10 ∧ order 3 2 2 = 10 ∧ order 3 2 4 = 11 ∧
      order 4 4 7 = 14 ∧ order 4 4 8 = 15 := by decide +kernel

assert_kernel_only order_cases
assert_kernel_only rank_fits
assert_kernel_only real_fits
assert_kernel_only order_complex
assert_kernel_only order_real
assert_kernel_only order_one
assert_kernel_only orders
end
end TetraStereo.Clar.TorCost
