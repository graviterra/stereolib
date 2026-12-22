import TetraStereo.Gaussian.ScalarGenerated
import TetraStereo.Gaussian.HatBicommutant
import TetraStereo.Gaussian.HatRankMetric

/-!
# Graviterra — reconstructing a closed subdiagram by endomorphisms

Take an arbitrary rank-closed rational subdiagram of the arithmetic
space. Every tuple has a least old support and its orbit is exactly
that support. Among arithmetic labels the invariant predicates are
precisely the old labels. Without any regularity condition on a map
the commutant of the preservers is exactly the old graph algebra.
-/

noncomputable section
namespace Graviterra.Reconstruction

open Set Function Hat ScalarTerms ScalarTable ScalarGenerated
variable {S : Hat.System} {D : Old (Space S)} {I J : Type} [Fintype I]

lemma caps (X : J → Set (I → Space S)) (h : ∀ j, D.has (X j))
    (s : Finset J) : D.has {v | ∀ j ∈ s, v ∈ X j} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.full (I := I)
  | @insert i t _ ih =>
    have e : {v | ∀ j ∈ insert i t, v ∈ X j} = X i ∩ {v | ∀ j ∈ t, v ∈ X j} := by
      ext
      simp
    rw [e]
    exact D.cap (h i) ih

variable (inc : InAmbient (ambient S) D) (cl : Closed (ambient S) D)
include inc cl

theorem intersection (X : J → Set (I → Space S)) (h : ∀ j, D.has (X j)) :
    D.has {v | ∀ j, v ∈ X j} := by
  apply closed_meet (D := {P | D.has P}) _ X (fun j => inc (h j)) (caps X h)
  intro L approx
  apply cl ⟨L,rfl⟩
  intro ε hε
  obtain ⟨P,hp,d⟩ := approx ε hε
  exact ⟨hat P,hp,(dist_symm _ _ _).trans_lt d⟩

theorem least (X : Set (I → Space S)) : D.has (meetsOf D X) := by
  let C := {P : Set (I → Space S) // D.has P ∧ X ⊆ P}
  have eq : meetsOf D X = {v | ∀ p : C, v ∈ p.val} := by
    ext v
    exact ⟨fun h p => h _ p.property.1 p.property.2,
      fun h P hp hs => h ⟨P,hp,hs⟩⟩
  rw [eq]
  exact intersection inc cl _ (fun p => p.property.1)

theorem equals_least (X : Set (I → Space S)) : X = meetsOf D X ↔ D.has X := by
  constructor
  · exact fun e => e.symm ▸ least inc cl X
  intro h
  exact Subset.antisymm (fun _ hx _ _ hs => hs hx) (fun _ hx => hx X h (Subset.refl _))

theorem tuple_label (x : I → Space S) : D.has (hull D x) := by
  have eq : hull D x = meetsOf D {x} := by
    ext
    simp only [hull,meetsOf,mem_setOf_eq,singleton_subset_iff]
  rw [eq]
  exact least inc cl _

variable [Module ℚ (Space S)] (lin : WithLinear D ℚ)
include lin

theorem orbit (x : I → Space S) :
    D.has {y | ∃ T : Module.End ℚ (Space S), EndPreserves D T ∧ T ∘ x = y} := by
  have e : {y | ∃ T : Module.End ℚ (Space S), EndPreserves D T ∧ T ∘ x = y} = hull D x := by
    ext y
    exact (end_orbit _ D inc lin _ _).symm
  rw [e]
  exact tuple_label inc cl _

theorem invariant {P : Set (I → Space S)} (hp : Named P) :
    (∀ T : Module.End ℚ (Space S), EndPreserves D T → ∀ x ∈ P, T ∘ x ∈ P) ↔ D.has P :=
  (restricted_invariant inc lin hp).trans (equals_least inc cl _)

theorem commutant (Y : Space S → Space S) :
    CommutesWith D ℚ Y ↔ D.has (ScalarTerms.graph Y) :=
  (restricted_commutant inc lin Y).trans (equals_least inc cl _)

#print axioms intersection
#print axioms least
#print axioms orbit
#print axioms invariant
#print axioms commutant

end Graviterra.Reconstruction
end
