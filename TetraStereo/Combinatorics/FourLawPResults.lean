import TetraStereo.Combinatorics.FourLawPExample

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

open Spectral

/-- Every independent budget at 31 needs at least 18 sites, but eight
already identify a specified word against every binary rival. -/
theorem separation_31 :
    (∀ k, Independent 31 k ↔ Even k ∧ 18 ≤ k) ∧
    (∀ y : ZMod 31 → Bool, parityCounts 8 Select.Example31.word = parityCounts 8 y ↔
      Select.Example31.word ∈ views y) := by
  haveI : Fact (Nat.Prime 31) := ⟨by decide⟩
  refine ⟨fun k => ?_,Select.Example31.identify⟩
  rw [independent_iff (by decide : 7 ≤ 31),show primeCost 31 = 18 by decide +kernel]

/-- The upper bound holds at every prime. A uniform prime constant below
six is already excluded at eleven. -/
theorem prime_bracket :
    (∀ p : ℕ, [Fact p.Prime] → orderAt p ≤ 18) ∧
    (∀ C : ℕ, (∀ p : ℕ, [Fact p.Prime] → orderAt p ≤ C) → 6 ≤ C) :=
  ⟨fun p _ => prime_bound p,prime_range⟩

assert_kernel_only prime_bracket
assert_kernel_only prime_bound
assert_kernel_only prime_parity
assert_kernel_only uniform_growth
assert_kernel_only odd_bound
assert_kernel_only binary_bound
assert_kernel_only prime_twopow
assert_kernel_only prime_safe
assert_kernel_only prime_mixed
assert_kernel_only registered_threshold
assert_kernel_only cyclic_threshold
assert_kernel_only step_threshold
assert_kernel_only independent_iff
assert_kernel_only prime_cost
assert_kernel_only prime_scan
assert_kernel_only Select.prime_eight
assert_kernel_only Select.certificate
assert_kernel_only separation_31
#print axioms prime_bound
#print axioms uniform_growth
#print axioms prime_scan
#print axioms cyclic_threshold
#print axioms independent_iff
#print axioms Select.prime_eight
#print axioms separation_31

end Law

end
end TetraStereo.Four
