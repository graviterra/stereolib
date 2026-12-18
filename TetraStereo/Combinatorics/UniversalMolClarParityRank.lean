import TetraStereo.Combinatorics.UniversalMolClarParityRegular
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Linear algebra for a maximal rank chart

A generalized inverse B of L gives a chart z ↦ z + B (F z - L z).
After changing coordinates by this chart the derivative still has
rank at most that of L. Its kernel is exactly the kernel of L.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Module
open scoped Classical Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem generalized (L : E →L[ℝ] E) : ∃ B : E →L[ℝ] E, ∀ x, L (B (L x)) = L x := by
  let f := L.toLinearMap
  obtain ⟨g,k⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p,u⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.range.subtype_injective)
  refine ⟨(g.comp p).toContinuousLinearMap,fun x => ?_⟩
  have a : p (f x) = f.rangeRestrict x :=
    LinearMap.congr_fun u (f.rangeRestrict x)
  change f (g (p (f x))) = f x
  rw [a]
  exact congrArg Subtype.val (LinearMap.congr_fun k (f.rangeRestrict x))

abbrev dimOut (L : E →L[ℝ] E) := finrank ℝ (LinearMap.range L.toLinearMap)

theorem maximal {F : E → E} {U : Set E} (ne : U.Nonempty) :
    ∃ x ∈ U, ∀ z ∈ U, dimOut (fderiv ℝ F z) ≤ dimOut (fderiv ℝ F x) := by
  let d := fun z => dimOut (fderiv ℝ F z)
  have b : BddAbove (d '' U) := by
    refine ⟨finrank ℝ E,?_⟩
    rintro _ ⟨z,_,rfl⟩
    exact (fderiv ℝ F z).toLinearMap.finrank_range_le
  obtain ⟨x,u,k⟩ := Nat.sSup_mem (ne.image d) b
  refine ⟨x,u,fun z hz => ?_⟩
  change d z ≤ d x
  rw [k]
  exact le_csSup b (Set.mem_image_of_mem d hz)

theorem kernel_chart {L M N B : E →L[ℝ] E} (top : dimOut M ≤ dimOut L)
    (e : ∀ x, L (B (M (N x))) = L x) :
    ∀ x, M (N x) = 0 ↔ L x = 0 := by
  let K := M.toLinearMap.comp N.toLinearMap
  have i : K.ker ≤ L.toLinearMap.ker := by
    intro x p
    change M (N x) = 0 at p
    change L x = 0
    rw [←e x,p,map_zero,map_zero]
  have j : finrank ℝ K.range ≤ dimOut L := le_trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range N.toLinearMap M.toLinearMap)) top
  have r : K.ker = L.toLinearMap.ker := by
    refine Submodule.eq_of_le_of_finrank_le i ?_
    unfold dimOut at j
    have u := K.finrank_range_add_finrank_ker
    have v := L.toLinearMap.finrank_range_add_finrank_ker
    omega
  intro x
  change x ∈ K.ker ↔ x ∈ L.toLinearMap.ker
  rw [r]

theorem regular_of_comp {M N : E →L[ℝ] E} (k : ∀ v, M (N v) = 0 → v = 0) :
    ∃ A : E ≃L[ℝ] E, M = A.toContinuousLinearMap := by
  have b : Function.Injective (M.comp N) := by
    intro x y h
    apply sub_eq_zero.mp
    exact k _ (by rw [map_sub,map_sub];exact sub_eq_zero.mpr h)
  have s : Function.Surjective (M.comp N).toLinearMap :=
    LinearMap.surjective_of_injective b
  have t : Function.Surjective M.toLinearMap := by
    intro y
    obtain ⟨x,h⟩ := s y
    exact ⟨N x,h⟩
  exact ⟨(LinearEquiv.ofInjectiveEndo M.toLinearMap
    (LinearMap.injective_iff_surjective.mpr t)).toContinuousLinearEquiv,rfl⟩

assert_kernel_only kernel_chart
end
end TetraStereo.Clar.Parity
