import TetraStereo.Combinatorics.UniversalMolClarSixRankAmbiguity

/-! # Each polynomial dependence removes at least one coordinate
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Frame
variable {I : Type*} [Fintype I] {S : Finset ℂ} {x : I → ℂ}

def omitAt (x : I → ℂ) (i : I) := (univ.erase i).image x

theorem smaller {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
    {A B : Subalgebra R E} {x : E} (h : A ≤ B)
    (t : Transcendental B x) : Transcendental A x := by
  letI : Algebra A B := (Subalgebra.inclusion h).toAlgebra
  letI : IsScalarTower A B E := .of_algebraMap_eq fun _ => rfl
  exact t.restrictScalars (R := A) (Subalgebra.inclusion_injective h)

theorem dependence (h : ¬ AlgebraicIndependent (rational S) x) :
    ∃ i, Over (S ∪ omitAt x i) (x i) := by
  by_contra! c
  apply h
  apply algebraicIndependent_of_finite_type' (R := rational S) (x := x) (fun _ _ e => Subtype.ext e)
  intro T _ _ i n
  let W := S ∪ omitAt x i
  have u : (Algebra.adjoin (rational S) (x '' T)).restrictScalars ℚ ≤ rational W := by
    rw [Algebra.restrictScalars_adjoin]
    apply Algebra.adjoin_le
    apply Set.union_subset
    · exact Algebra.adjoin_mono (coe_subset.mpr subset_union_left)
    rintro _ ⟨j,m,rfl⟩
    exact algebra_gen (mem_union_right _ (mem_image_of_mem _
      (mem_erase.mpr ⟨fun e => n (e ▸ m),mem_univ _⟩)))
  have b : Transcendental (rational W) (x i) := c i
  exact smaller (A := (Algebra.adjoin (rational S) (x '' T)).restrictScalars ℚ) (B := rational W) u b

theorem reduced (h : ¬ AlgebraicIndependent (rational S) x) :
    ∃ T : Finset ℂ, T.card < Fintype.card I ∧ Covers (S ∪ T) (entries x) := by
  obtain ⟨i,m⟩ := dependence h
  refine ⟨omitAt x i,?_,?_⟩
  · exact lt_of_le_of_lt card_image_le (by
      simpa using card_erase_lt_of_mem (mem_univ i))
  intro z e
  obtain ⟨j,u,rfl⟩ := mem_image.mp e
  rcases eq_or_ne j i with rfl|n
  · exact m
  exact over_mem (mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨n,u⟩)))

assert_kernel_only reduced
end
end TetraStereo.Clar.Six.Rank
