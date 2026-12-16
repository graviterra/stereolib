import TetraStereo.Combinatorics.FourLawPSafe
import Mathlib.Data.Nat.Factorization.PrimePow

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

open Spectral

theorem prime_bound (p : ℕ) [Fact p.Prime] : orderAt p ≤ 18 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl|h
  · exact cutoff.mpr (minority_bound (by decide) (by decide) (by decide))
  exact prime_eighteen p (Nat.odd_iff.mpr h)

theorem prime_parity (p : ℕ) [Fact p.Prime] (x y : ZMod p → Bool) :
    parityCounts 18 x = parityCounts 18 y ↔ x ∈ views y :=
  (exact_parity (by decide : Even 18) (by decide)).mp (prime_bound p) x y

/-- Uniform linear coefficient with the small-rank cases separated. -/
theorem uniform_growth (n : ℕ) [NeZero n] (hn : 1 < n) :
    n.primeFactors.card ≤ 2 * orderAt n ∧ orderAt n ≤ 45 * n.primeFactors.card := by
  refine ⟨(linear_growth n hn).1,?_⟩
  have hpos := prime_count hn
  by_cases h : n.primeFactors.card = 1
  · obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff n).mp
      (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
    rcases hq.eq_two_or_odd with rfl|ho
    · obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
      have := binary_bound m
      omega
    have := odd_bound (Nat.odd_iff.mpr ho).pow hn
    omega
  have := fourier_upper n
  omega

theorem prime_range (C : ℕ) (h : ∀ p : ℕ, [Fact p.Prime] → orderAt p ≤ C) : 6 ≤ C := by
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  simpa only [eleven] using h 11

assert_kernel_only prime_bound
assert_kernel_only prime_parity
assert_kernel_only uniform_growth
assert_kernel_only prime_range

end Law

end
end TetraStereo.Four
