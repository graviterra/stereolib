import TetraStereo.Combinatorics.FourLawFOuter
import TetraStereo.Combinatorics.FourLawResults

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

/-- The former translation and quotient hypotheses are now discharged.
All nonzero lengths, all binary words, all degrees of spectral sparsity. -/
theorem fourier_upper (n : ℕ) [NeZero n] :
    orderAt n ≤ 18 * (n.primeFactors.card + 3) :=
  (rank_bridge (Spectral.inner_bound n) (Spectral.outer_bound n 6)).2

theorem fourier_growth (n : ℕ) [NeZero n] :
    n.primeFactors.card ≤ orderAt n + 2 ∧ orderAt n ≤ 18 * (n.primeFactors.card + 3) :=
  ⟨omega_bound n,fourier_upper n⟩

/-- A family of ring lengths admits a uniform bound on the number of
sites per reading exactly when its distinct-prime counts are bounded. -/
theorem bounded_iff (P : ℕ → Prop) :
    (∃ k : ℕ, ∀ n : ℕ, [NeZero n] → P n → orderAt n ≤ k) ↔
    (∃ r : ℕ, ∀ n : ℕ, [NeZero n] → P n → n.primeFactors.card ≤ r) := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k+2,fun n _ hn => (omega_bound n).trans (Nat.add_le_add_right (h n hn) 2)⟩
  rintro ⟨r,h⟩
  exact ⟨18*(r+3),fun n _ hn => (fourier_upper n).trans
    (Nat.mul_le_mul_left 18 (Nat.add_le_add_right (h n hn) 3))⟩

/-- The numerical bound is directly a parity-scanner guarantee. -/
theorem parity_upper (n : ℕ) [NeZero n] (x y : ZMod n → Bool) :
    parityCounts (18*(n.primeFactors.card+3)) x =
      parityCounts (18*(n.primeFactors.card+3)) y ↔ x ∈ views y :=
  (exact_parity (by exact Even.mul_right (by decide : Even 18) _) (by omega)).mp
    (fourier_upper n) x y

assert_kernel_only Spectral.helly
assert_kernel_only Spectral.reconstruct
assert_kernel_only Spectral.inner_bound
assert_kernel_only Spectral.outer_bound
assert_kernel_only fourier_upper
assert_kernel_only fourier_growth
assert_kernel_only bounded_iff
assert_kernel_only parity_upper
#print axioms fourier_upper
#print axioms bounded_iff
#print axioms parity_upper

end Law

end
end TetraStereo.Four
