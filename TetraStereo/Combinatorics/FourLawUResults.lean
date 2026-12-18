import TetraStereo.Combinatorics.FourLawUMeter

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}
variable [Fact p.Prime] {v : Word p}

theorem full_implies_six (coverage : ∀ v : Word p, Wins v ∨ Wins (flip v)) :
    orderAt p ≤ 6 := by
  apply cutoff.mpr
  intro x y eq
  exact (identified x ((precise x).mpr (coverage x)) y).mp
    ((one_arity (by decide) (by decide)).mpr eq)

/-- Over just the prime lengths at which the algorithm succeeds for
every input, the uniform optimum is already six, witnessed at eleven. -/
theorem recovered_optimum (b : ℕ) :
    (∀ p : ℕ, ∀ [Fact p.Prime], (∀ v : Word p, (execute (parityCounts 6 v)).Nonempty) →
        orderAt p ≤ b) ↔ 6 ≤ b := by
  constructor
  · intro h
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    have t := h 11 (small_primes (by decide))
    rwa [eleven] at t
  intro h p _ allv
  exact (full_implies_six (fun x => (precise x).mp (allv x))).trans h

/-- A counterexample to six would require an empty decoder, in
addition to the previously proved spectral and geometric restrictions. -/
theorem remaining :
    6 < orderAt p ↔ 17 ≤ p ∧ ¬ ((p-1)/2).Prime ∧
      ∃ v w : Word p, parityCounts 6 v = parityCounts 6 w ∧ v ∉ views w ∧
        execute (parityCounts 6 v) = ∅ ∧ ¬ Certified (parityCounts 6 v) ∧
        ∀ z, z ∈ views v ∨ z ∈ views w → Closing.Hard z := by
  constructor
  · intro high
    obtain ⟨large,unsafePrime,_,_⟩ := Fold.six_boundary.mp high
    have hp := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have ex : ¬ Resolves p 6 := fun h => high.not_ge (cutoff.mpr h)
    unfold Resolves at ex
    push Not at ex
    obtain ⟨v,w,t,bad⟩ := ex
    have e := (one_arity (by decide : Even 6) (by decide : 0 < 6)).mpr t
    exact ⟨large,unsafePrime,v,w,e,bad,not_nonempty_iff_eq_empty.mp
      (fun h => bad ((identified v h w).mp e)),
      fun c => bad ((certified_six hp c w).mp e),Closing.whole hp t bad⟩
  rintro ⟨_,_,v,w,t,bad,_⟩
  exact lt_of_not_ge fun h => bad (cutoff.mp h v w
    ((one_arity (by decide) (by decide)).mp t))

assert_kernel_only uncertainty_six
assert_kernel_only certified_six
assert_kernel_only sweep_iff
assert_kernel_only matrix_read
assert_kernel_only poly_calls
assert_kernel_only operations
assert_kernel_only precise
assert_kernel_only returned
assert_kernel_only four
assert_kernel_only five
assert_kernel_only balanced
assert_kernel_only through_thirteen
assert_kernel_only full_implies_six
assert_kernel_only recovered_optimum
assert_kernel_only remaining
#print axioms full_implies_six
#print axioms recovered_optimum
#print axioms remaining

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
