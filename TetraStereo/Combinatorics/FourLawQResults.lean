import TetraStereo.Combinatorics.FourLawQBoundary

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

open Spectral

/-- At 31 the old independent strategy needs eighteen, the folded approach
works for every word with twelve, and a certified word only needs six. -/
theorem refined_31 :
    (∀ k, Independent 31 k ↔ Even k ∧ 18 ≤ k) ∧ orderAt 31 ≤ 12 ∧
    (∀ y : ZMod 31 → Bool, parityCounts 6 Select.Example31.word = parityCounts 6 y ↔
      Select.Example31.word ∈ views y) := by
  haveI : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact ⟨separation_31.1,Fold.three_mod_four (by decide),Select.identify_31⟩

/-- The uniform safe-prime optimum with exact order-six observations. -/
theorem safe_measurement (k : ℕ) :
    (∀ p : ℕ, ∀ [Fact p.Prime], ((p-1)/2).Prime → orderAt p ≤ k) ↔ 6 ≤ k :=
  Fold.safe_optimal k

theorem safe_parity [Fact p.Prime] (hq : ((p-1)/2).Prime) (x y : ZMod p → Bool) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y :=
  (exact_parity (by decide) (by decide)).mp (Fold.safe_six hq) x y

assert_kernel_only Select.synthesis
assert_kernel_only Select.obstruction
assert_kernel_only Select.prime_failure
assert_kernel_only Mirror.dihedral
assert_kernel_only Select.prime_six
assert_kernel_only Select.ElevenCert.sharp
assert_kernel_only Fold.three_mod_four
assert_kernel_only Fold.even_half
assert_kernel_only Multiplier.Regular.matching
assert_kernel_only Fold.safe_failure
assert_kernel_only Fold.failure_iff_center
assert_kernel_only Fold.safe_six
assert_kernel_only Fold.safe_optimal
assert_kernel_only Select.common_blind
assert_kernel_only Fold.use_pair
assert_kernel_only Fold.two_requests
assert_kernel_only Fold.six_boundary
assert_kernel_only refined_31
assert_kernel_only safe_measurement
assert_kernel_only safe_parity
#print axioms Select.synthesis
#print axioms Select.obstruction
#print axioms Select.prime_failure
#print axioms Mirror.dihedral
#print axioms Select.prime_six
#print axioms Select.ElevenCert.sharp
#print axioms Fold.three_mod_four
#print axioms Fold.even_half
#print axioms Multiplier.Regular.matching
#print axioms Fold.safe_failure
#print axioms Fold.failure_iff_center
#print axioms Fold.safe_six
#print axioms Fold.safe_optimal
#print axioms Select.common_blind
#print axioms Fold.use_pair
#print axioms Fold.two_requests
#print axioms Fold.six_boundary
#print axioms refined_31
#print axioms safe_measurement
#print axioms safe_parity

end Law

end
end TetraStereo.Four
