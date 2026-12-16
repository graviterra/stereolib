import TetraStereo.Combinatorics.FourLawComposition
import TetraStereo.Combinatorics.FourLawPolynomial
import TetraStereo.Combinatorics.FourLawPrimes
import TetraStereo.Combinatorics.FourLawRank
import TetraStereo.Combinatorics.FourLawPrimitive
import TetraStereo.Combinatorics.FourLawDiagonal

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

/-- Exact length law in terms of primitive word pairs only. -/
theorem primitive_law (two : 2 ≤ k) :
    orderAt n ≤ k ↔ ∀ m : ℕ, [NeZero m] → m ∣ n → ∀ x y : ZMod m → Bool,
      Primitive x → Primitive y → depth x y ≤ k := by
  constructor
  · exact fun h _ _ d x y _ _ => (depth_le x y).trans ((divides d).trans h)
  intro h
  apply (primitive_cutoff two).mpr
  intro m hm d x y px py eq
  by_contra bad
  exact (not_lt_of_ge (h m d x y px py)) ((depth_law bad).mp (complete_record.mpr eq))

/-- Every separating degree has a witness built from one of the two templates. -/
theorem templates :
    record k w = record k v ↔
      moment k w w = moment k w v ∧ moment k v w = moment k v v := by
  rw [complete_record]
  constructor
  · exact fun eq => ⟨same_moment eq w,same_moment eq v⟩
  rintro ⟨a,b⟩
  exact moment_law.mp (by rw [Tie,a,b])

theorem eight : 8 ≤ orderAt 6126120 := by
  have a := Rise.six_counterexample
  exact lower (complete_record.mp ((a.exactOrder 7).mpr (by decide))) a.distinct

theorem exact_parity (ev : Even k) (hk : 0 < k) :
    orderAt n ≤ k ↔ ∀ x y : ZMod n → Bool,
      parityCounts k x = parityCounts k y ↔ x ∈ views y := by
  simp only [exact_order,complete_record,one_arity ev hk]

/-- Arithmetic corollary with the two finite abelian reconstruction premises exposed. -/
theorem rank_bridge (t : TranslationBound n 6)
    (q : QuotientBound n 6 (3*(n.primeFactors.card+3))) :
    n.primeFactors.card ≤ orderAt n + 2 ∧ orderAt n ≤ 18*(n.primeFactors.card+3) :=
  ⟨omega_bound n,by have := compose_bounds t q; omega⟩

assert_kernel_only exact_order
assert_kernel_only exact_parity
assert_kernel_only max_contact
assert_kernel_only depth_law
assert_kernel_only templates
assert_kernel_only moment_law
assert_kernel_only bucket
assert_kernel_only contrast_nonneg
assert_kernel_only even_order
assert_kernel_only three
assert_kernel_only seven
assert_kernel_only eleven
assert_kernel_only eight
assert_kernel_only omega_fails
assert_kernel_only repeat_iff
assert_kernel_only divides
assert_kernel_only same_block
assert_kernel_only primitive_law
assert_kernel_only cycle_bound
assert_kernel_only primes_lower
assert_kernel_only omega_bound
assert_kernel_only compose_bounds
assert_kernel_only rank_bridge

#print axioms max_contact
#print axioms exact_order
#print axioms primitive_law
#print axioms omega_fails
#print axioms omega_bound
#print axioms rank_bridge

end Law

end
end TetraStereo.Four
