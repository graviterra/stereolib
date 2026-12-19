import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Real witnesses of minimal primes of polynomial identities

Use the identities of actual states along a filter, including the
restrictions imposed by the observation. A minimal prime is realized
by a refinement of that very filter. Finite lists of polynomial zero
and nonzero tests therefore have simultaneous real witnesses.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open MvPolynomial

variable {J : Type} {L : Filter (J → ℝ)} {P : Ideal (MvPolynomial J ℝ)}

def identities (L : Filter (J → ℝ)) : Ideal (MvPolynomial J ℝ) where
  carrier := {f | ∀ᶠ x in L, eval x f = 0}
  zero_mem' := Eventually.of_forall fun x => map_zero (eval x)
  add_mem' := by
    intro a b ha hb
    exact (Eventually.and ha hb).mono fun x h => by rw [map_add,h.1,h.2,zero_add]
  smul_mem' := by
    intro a b hb
    exact Eventually.mono hb fun x h => by rw [smul_eq_mul,map_mul,h,mul_zero]

theorem mem_id {f : MvPolynomial J ℝ} :
    f ∈ identities L ↔ ∀ᶠ x in L, eval x f = 0 := Iff.rfl

theorem refine_id {U : Filter (J → ℝ)} (h : U ≤ L) : identities L ≤ identities U :=
  fun _ a => (mem_id.mp a).filter_mono h

theorem ultra_prime (U : Ultrafilter (J → ℝ)) : (identities (U : Filter (J → ℝ))).IsPrime := by
  constructor
  · intro h
    have a : (1 : MvPolynomial J ℝ) ∈ identities (U : Filter (J → ℝ)) := by rw [h]; exact Submodule.mem_top
    obtain ⟨x,e⟩ := (mem_id.mp a).exists
    simp at e
  intro a b h
  rw [mem_id,mem_id,← Ultrafilter.eventually_or]
  exact (mem_id.mp h).mono fun x e => by rwa [map_mul,mul_eq_zero] at e

/-- Adjoin the demand that every polynomial outside P be nonzero.
Finite conjunctions become products as P is prime. -/
private def avoidance (L : Filter (J → ℝ)) (hp : P.IsPrime) : Filter (J → ℝ) where
  sets := {s | ∃ f ∉ P, ∀ᶠ x in L, eval x f ≠ 0 → x ∈ s}
  univ_sets := ⟨1,hp.one_notMem,Eventually.of_forall fun _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨f,e,u⟩ h
    exact ⟨f,e,u.mono fun x a b => h (a b)⟩
  inter_sets := by
    rintro s t ⟨f,e,u⟩ ⟨g,d,v⟩
    refine ⟨f*g,fun h => (hp.mem_or_mem h).elim e d,?_⟩
    filter_upwards [u,v] with x a b ne
    rw [map_mul,mul_ne_zero_iff] at ne
    exact ⟨a ne.1,b ne.2⟩

theorem realize_prime (p : P ∈ (identities L).minimalPrimes) :
    ∃ U : Ultrafilter (J → ℝ), (U : Filter _) ≤ L ∧ identities (U : Filter (J → ℝ)) = P := by
  have hp := p.1.1
  have proper : (avoidance L hp).NeBot := by
    rw [Filter.neBot_iff,Ne,← empty_mem_iff_bot]
    rintro ⟨f,u,h⟩
    apply u
    apply p.1.2
    exact h.mono fun x v => Classical.byContradiction fun t => v t
  obtain ⟨U,u⟩ := Ultrafilter.exists_le (avoidance L hp)
  have small : (U : Filter _) ≤ L := u.trans (by
    intro s h
    exact ⟨1,hp.one_notMem,Eventually.mono h fun x a _ => a⟩)
  have le : identities (U : Filter (J → ℝ)) ≤ P := by
    intro f h
    by_contra bad
    have e : ∀ᶠ x in U, eval x f ≠ 0 :=
      u (show {x | eval x f ≠ 0} ∈ avoidance L hp from
        ⟨f,bad,Eventually.of_forall fun _ => id⟩)
    obtain ⟨x,k,d⟩ := (e.and (mem_id.mp h)).exists
    exact k d
  exact ⟨U,small,le_antisymm le (p.2 ⟨ultra_prime U,refine_id small⟩ le)⟩

theorem simultaneous {B : Type} [Finite B] (p : P ∈ (identities L).minimalPrimes)
    (test : B → MvPolynomial J ℝ) :
    ∃ᶠ x in L, ∀ b, eval x (test b) = 0 ↔ test b ∈ P := by
  obtain ⟨U,u,rfl⟩ := realize_prime p
  refine Frequently.filter_mono ?_ u
  apply Eventually.frequently
  refine eventually_all.mpr fun i => ?_
  by_cases h : test i ∈ identities (U : Filter (J → ℝ))
  · exact (mem_id.mp h).mono fun _ a => iff_of_true a h
  have e : ∀ᶠ x in U, ¬ eval x (test i) = 0 := Ultrafilter.eventually_not.mpr h
  exact e.mono fun _ a => iff_of_false a h

assert_kernel_only mem_id
assert_kernel_only refine_id
assert_kernel_only ultra_prime
assert_kernel_only realize_prime
assert_kernel_only simultaneous
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor
