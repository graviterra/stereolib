import TetraStereo.KernelOnly
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Preorder.Finite

/-!
# Propagation of local flexibility through a connected linkage

The space of valid placements can be infinite and need not be compact.
Only the sets of successful tests form a finite family. At a maximal
member any repair preserving all previously successful tests is redundant.
Applied to noncollinearity of triples, this makes the set of bent sites
closed under passing to a neighbour.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex

variable {X I J : Type}

/-- A maximal collection of simultaneously satisfied tests exists. -/
theorem maximize [Fintype J] (valid : X → Prop) (test : X → J → Prop)
    (seed : ∃ x, valid x) :
    ∃ x, valid x ∧ ∀ y, valid y → (∀ j, test x j → test y j) → ∀ j, test y j → test x j := by
  let successes (x : X) : Set J := {j | test x j}
  obtain ⟨x,hx,top⟩ := Set.Finite.exists_maximalFor' successes {x | valid x}
    (Set.toFinite _) seed
  exact ⟨x,hx,fun _ hy keep _ hj => top hy (fun k hk => keep k hk) hj⟩

/-- If each failed test can be repaired without losing any successful
test, one placement passes all the tests. -/
theorem fulfill [Fintype J] (valid : X → Prop) (test : X → J → Prop)
    (seed : ∃ x, valid x)
    (repair : ∀ x, valid x → ∀ j, ¬test x j →
      ∃ y, valid y ∧ (∀ k, test x k → test y k) ∧ test y j) :
    ∃ x, valid x ∧ ∀ j, test x j := by
  obtain ⟨x,hx,top⟩ := maximize valid test seed
  refine ⟨x,hx,fun j => ?_⟩
  by_contra bad
  obtain ⟨y,hy,keep,fixed⟩ := repair x hx j bad
  exact bad (top y hy keep j fixed)

/-- Every ordered triple of distinct sites containing the specified site. -/
def around (good : I → I → I → Prop) (i : I) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → (i = a ∨ i = b ∨ i = c) → good a b c

/-- A single bent site suffices to start propagation. At the chosen
placement all tests involving a bent site pass, forcing each neighbour to
be bent as well. No invariance of the tests under reordering is assumed. -/
theorem spread [Fintype I] (valid : X → Prop) (good : X → I → I → I → Prop)
    (bent : X → I → Prop) (bond : I → I → Prop)
    (seed : ∃ x, valid x) (start : ∀ x, valid x → ∃ i, bent x i)
    (connected : ∀ P : I → Prop, (∃ i, P i) → (∀ i j, P i → bond i j → P j) → ∀ i, P i)
    (propagate : ∀ x, valid x → ∀ i j, bent x i → bond i j → around (good x) i → bent x j)
    (repair : ∀ x, valid x → ∀ i, bent x i → ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      (i = a ∨ i = b ∨ i = c) → ¬good x a b c →
      ∃ y, valid y ∧ (∀ d e f, good x d e f → good y d e f) ∧ good y a b c) :
    ∃ x, valid x ∧ ∀ a b c, a ≠ b → a ≠ c → b ≠ c → good x a b c := by
  let test (x : X) (t : I × I × I) := good x t.1 t.2.1 t.2.2
  obtain ⟨x,hx,top⟩ := maximize valid test seed
  have localGood (i : I) (bi : bent x i) : around (good x) i := by
    intro a b c ab ac bc hit
    by_contra bad
    obtain ⟨y,hy,keep,fixed⟩ := repair x hx i bi a b c ab ac bc hit bad
    exact bad (top y hy (fun t => keep t.1 t.2.1 t.2.2) (a,b,c) fixed)
  have allBent := connected (bent x) (start x hx) fun i j bi ij =>
    propagate x hx i j bi ij (localGood i bi)
  exact ⟨x,hx,fun a b c ab ac bc => localGood a (allBent a) a b c ab ac bc (Or.inl rfl)⟩

assert_kernel_only maximize
assert_kernel_only fulfill
assert_kernel_only spread

end TetraStereo.Combinatorics.RingBoundary.Flex
