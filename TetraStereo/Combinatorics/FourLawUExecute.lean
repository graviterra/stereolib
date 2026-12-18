import TetraStereo.Combinatorics.FourLawUTwo

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve
open Finset

def execute {n : ℕ} [NeZero n] (D : Data n) : Finset (Word n) := solve D

/-- Singleton simulation. A nonzero step contributes one negative
start for each offset occurring an odd number of times. -/
def singletonInput (n : ℕ) [NeZero n] : Data n :=
  fun t => (n-1) * (univ.filter fun i => (0::t.val).count i % 2 = 1).card

#eval (execute (singletonInput 2)).card
#eval (execute (singletonInput 3)).card

variable {p : ℕ} [Fact p.Prime]

theorem returned (v : Word p) : execute (parityCounts 6 v) ⊆ views v := by
  by_cases e : p = 2
  · subst p;exact (solves_two v).2
  rw [execute,solve,if_neg e]
  exact program_sound ((Fact.out : p.Prime).odd_of_ne_two e) v

theorem precise (v : Word p) :
    (execute (parityCounts 6 v)).Nonempty ↔ Wins v ∨ Wins (flip v) := by
  by_cases e : p = 2
  · subst p
    exact iff_of_true (solves_two v).1 (through_thirteen (by decide) v)
  rw [execute,solve,if_neg e]
  exact exact_success ((Fact.out : p.Prime).odd_of_ne_two e) v

theorem small_primes (hp : p ≤ 13) (v : Word p) :
    (execute (parityCounts 6 v)).Nonempty :=
  (precise v).mpr (through_thirteen hp v)

theorem identified (v : Word p) (h : (execute (parityCounts 6 v)).Nonempty) (w : Word p) :
    parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  obtain ⟨b,hb⟩ := h
  refine ⟨fun e => common (returned v hb) (returned w ?_),
    fun g => (one_arity (by decide) (by decide)).mpr (view_eq g _)⟩
  rwa [← e]

assert_kernel_only returned
assert_kernel_only precise
assert_kernel_only small_primes
assert_kernel_only identified
#print axioms returned
#print axioms precise
#print axioms small_primes
#print axioms identified
end TetraStereo.Four.Law.Spectral.Anchor.Resolve
