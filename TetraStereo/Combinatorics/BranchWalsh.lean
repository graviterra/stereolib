import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import TetraStereo.KernelOnly

/-! # A divisibility bound for integer Walsh comparisons

A toggle is a Boolean coordinate. In a branch comparison one toggle can
change the same branch bit in two slots, preserving the zero sum of the
frequencies. The divisibility argument needs only vanishing on short lists
of distinct toggles. It allows repeated characters and signed weights.

The graph argument giving the vanishing, the product formula at the
distinguishing input and the bound on the sum of coefficient magnitudes
are separate hypotheses of the final result.
-/

namespace TetraStereo.Combinatorics.BranchWalsh

variable {A I J : Type*}

/-- The integer sum of characters at the input with set of active bits `s`.
The `a`-th character changes sign on toggling `i` exactly when `flip a i`. -/
def walsh (rows : Finset A) (flip : A → I → Bool) (w : A → ℤ) (s : Finset I) : ℤ :=
  ∑ a ∈ rows, w a * ∏ i ∈ s, (if flip a i then (-1 : ℤ) else 1)

/-- Half the difference in one coordinate is again an integer Walsh sum. -/
theorem toggle [DecidableEq I] (rows : Finset A) (flip : A → I → Bool)
    (w : A → ℤ) {s : Finset I} {i : I} (hi : i ∉ s) :
    walsh rows flip w (insert i s) = walsh rows flip w s +
      2 * walsh rows flip (fun a => if flip a i then -w a else 0) s := by
  unfold walsh
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_insert hi]
  cases h : flip a i <;> simp [h]
  ring

/-- Vanishing below weight `d` on the subcube of `s` forces divisibility
by `2^d` at `s`. Taking restrictions gives the same result everywhere. -/
theorem pow_dvd_of_vanishing (rows : Finset A) (flip : A → I → Bool)
    (w : A → ℤ) (s : Finset I) (d : ℕ)
    (zero : ∀ t ⊆ s, t.card < d → walsh rows flip w t = 0) :
    (2 : ℤ) ^ d ∣ walsh rows flip w s := by
  classical
  induction s using Finset.induction_on generalizing w d with
  | empty =>
    cases d with
    | zero => simp
    | succ d =>
      rw [zero ∅ (by simp) (by simp)]
      exact dvd_zero _
  | @insert i s hi ih =>
    cases d with
    | zero => simp
    | succ d =>
      have old : ∀ t ⊆ s, t.card < d + 1 → walsh rows flip w t = 0 :=
        fun t ht => zero t (ht.trans (Finset.subset_insert i s))
      let v : A → ℤ := fun a => if flip a i then -w a else 0
      have diff : ∀ t ⊆ s, t.card < d → walsh rows flip v t = 0 := by
        intro t ht small
        have hit : i ∉ t := fun h => hi (ht h)
        have step := zero (insert i t) (Finset.insert_subset_insert i ht)
          (by rw [Finset.card_insert_of_notMem hit]; omega)
        rw [toggle rows flip w hit, old t ht (by omega)] at step
        change 0 + 2 * walsh rows flip v t = 0 at step
        omega
      rw [toggle rows flip w hi]
      refine dvd_add (ih w (d + 1) old) ?_
      rw [pow_succ']
      exact mul_dvd_mul_left 2 (ih v d diff)

/-- Each factor contributes at least one plus its exponent of two.
Hence a product divisible by `2^d` costs at least `d` beyond one per slot. -/
theorem sum_bound_of_product (slots : Finset J) (c : J → ℕ) (d : ℕ)
    (nz : ∀ j ∈ slots, c j ≠ 0) (dvd : 2 ^ d ∣ ∏ j ∈ slots, c j) :
    slots.card + d ≤ ∑ j ∈ slots, c j := by
  have val := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Finset.prod_ne_zero_iff.mpr nz)).mp dvd
  rw [Nat.factorization_prod_apply nz] at val
  calc
    _ ≤ slots.card + ∑ j ∈ slots, (c j).factorization 2 := Nat.add_le_add_left val _
    _ = ∑ j ∈ slots, (1 + (c j).factorization 2) := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have pos := Nat.pos_of_ne_zero (nz j hj)
      have lower : 2 ^ (c j).factorization 2 ≤ c j :=
        Nat.le_of_dvd pos ((Nat.prime_two.pow_dvd_iff_le_factorization (nz j hj)).mpr le_rfl)
      have growth : ∀ n : ℕ, 1 + n ≤ 2 ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ]; omega
      exact (growth _).trans lower

/-- A first discrepancy on `k` slots requires at least `2k-2` counts
whenever inputs with fewer than `k-1` toggles vanish, the absolute discrepancy
is twice a product of positive integer magnitudes, and their sum fits in
the population. No restriction on the number of toggle coordinates is needed. -/
theorem count_bound (rows : Finset A) (flip : A → I → Bool)
    (w : A → ℤ) (s : Finset I) (slots : Finset J) (c : J → ℕ) (N : ℕ)
    (size : 2 ≤ slots.card)
    (zero : ∀ t ⊆ s, t.card < slots.card - 1 → walsh rows flip w t = 0)
    (gap : (walsh rows flip w s).natAbs = 2 * ∏ j ∈ slots, c j)
    (nz : ∀ j ∈ slots, c j ≠ 0) (mass : ∑ j ∈ slots, c j ≤ N) :
    2 * slots.card - 2 ≤ N := by
  have dvd := Int.natAbs_dvd_natAbs.mpr (pow_dvd_of_vanishing rows flip w s _ zero)
  rw [gap, Int.natAbs_pow] at dvd
  change 2 ^ (slots.card - 1) ∣ 2 * ∏ j ∈ slots, c j at dvd
  rw [show slots.card - 1 = slots.card - 2 + 1 by omega, pow_succ'] at dvd
  have reduced := (mul_dvd_mul_iff_left (show (2 : ℕ) ≠ 0 by decide)).mp dvd
  have lower := sum_bound_of_product slots c _ nz reduced
  omega

end TetraStereo.Combinatorics.BranchWalsh

assert_kernel_only TetraStereo.Combinatorics.BranchWalsh.toggle
assert_kernel_only TetraStereo.Combinatorics.BranchWalsh.pow_dvd_of_vanishing
assert_kernel_only TetraStereo.Combinatorics.BranchWalsh.sum_bound_of_product
assert_kernel_only TetraStereo.Combinatorics.BranchWalsh.count_bound
