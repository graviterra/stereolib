import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuExternal
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Injectivity in an integer linear pencil
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The codomain need not be finite-dimensional. -/
theorem pencil {F : V →ₗ[ℂ] W} (h : Function.Injective F) (G : V →ₗ[ℂ] W) :
    ∃ t : ℕ, 0 < t ∧ Function.Injective ((t : ℂ) • F + G) := by
  obtain ⟨L,e⟩ := F.exists_leftInverse_of_injective (ker_eq_bot.mpr h)
  let A : Module.End ℂ V := L.comp G
  have u : Function.Injective (fun k : ℕ => -((k+1 : ℕ) : ℂ)) := by
    intro i j a
    simp only [neg_inj,Nat.cast_inj] at a
    omega
  obtain ⟨_,⟨k,rfl⟩,b⟩ := (Set.infinite_range_of_injective u).exists_notMem_finite
    A.finite_hasEigenvalue
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x z
  by_contra n
  apply b
  change A.HasEigenvalue (-((k+1 : ℕ) : ℂ))
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
  refine ⟨?_,n⟩
  have v := congrArg L z
  have w : L (F x) = x := DFunLike.congr_fun e x
  rw [add_apply,smul_apply,map_add,map_smul,w,map_zero] at v
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right v

assert_kernel_only pencil
end
end TetraStereo.Clar.Six.Curve
