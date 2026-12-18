import TetraStereo.Combinatorics.UniversalMolClarSixBethePatch
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Algebra.FreeAlgebra.Cardinality

/-! # Finite rank and countable closure in the algebraic matroid of complex numbers
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


abbrev rational (S : Finset ℂ) := Algebra.adjoin ℚ (S : Set ℂ)

def Over (S : Finset ℂ) (x : ℂ) := IsAlgebraic (rational S) x

def M := AlgebraicIndependent.matroid ℚ ℂ

def Indep (S : Finset ℂ) := M.Indep (S : Set ℂ)

variable {S T : Finset ℂ} {z : ℂ}

theorem over_iff : Over S z ↔ z ∈ M.closure (S : Set ℂ) := by
  rw [M,AlgebraicIndependent.matroid_closure_eq]
  rfl

theorem over_card (h : Indep S) (g : ∀ z ∈ S, Over T z) : S.card ≤ T.card := by
  have e : (S : Set ℂ) ⊆ M.closure (T : Set ℂ) := fun _ k => over_iff.mp (g _ k)
  have r := M.eRk_mono e
  rw [M.eRk_closure_eq,Matroid.Indep.eRk_eq_encard h] at r
  simpa using r.trans (M.eRk_le_encard _)

theorem over_mem (e : z ∈ S) : Over S z := by
  apply over_iff.mpr
  exact M.subset_closure _ (by simp [M]) e

theorem countable_over (S : Finset ℂ) : Set.Countable {z | Over S z} := by
  haveI : Countable (rational S) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    exact (Algebra.cardinalMk_adjoin_le ℚ (S : Set ℂ)).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  exact Algebraic.countable (rational S) ℂ

theorem empty_indep : Indep ∅ := by
  rw [Indep,coe_empty]
  exact M.empty_indep

theorem Indep.insert (h : Indep S) (e : ¬ Over S z) : Indep (insert z S) := by
  rw [Indep,coe_insert]
  apply (AlgebraicIndependent.matroid_indep_iff.mp h).insert
  rwa [Set.image_id]

theorem Indep.restrict (h : Indep S) (e : T ⊆ S) : Indep T :=
  Matroid.Indep.subset h (coe_subset.mpr e)

assert_kernel_only over_card
assert_kernel_only countable_over
assert_kernel_only Indep.insert
end
end TetraStereo.Clar.Six.Frame
