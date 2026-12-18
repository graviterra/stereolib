import TetraStereo.Combinatorics.UniversalSpinSeam
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The binary product Hilbert space

The orthonormal vectors are indexed by all binary strings on the site
set. Site permutations act by reindexing these vectors. We construct
the linear representation and verify unitarity directly by isometry.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Binary
open Equiv Module

abbrev Space (I : Type) [Fintype I] [DecidableEq I] := EuclideanSpace ℂ (I → Bool)

variable (I : Type) [Fintype I] [DecidableEq I]

def basis : Basis (I → Bool) ℂ (Space I) :=
  (EuclideanSpace.basisFun (I → Bool) ℂ).toBasis

theorem orthonormal : Orthonormal ℂ (basis I) :=
  (EuclideanSpace.basisFun (I → Bool) ℂ).orthonormal

private def reindex (g : Perm I) : Space I ≃ₗᵢ[ℂ] Space I :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (g.arrowCongr (Equiv.refl Bool))

private def linear (g : Perm I) : Module.End ℂ (Space I) :=
  (reindex I g).toLinearEquiv.toLinearMap

private theorem linear_basis (g : Perm I) (x : I → Bool) :
    linear I g (basis I x) = basis I (x ∘ (g⁻¹ : Perm I)) := by
  simp only [basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact EuclideanSpace.piLpCongrLeft_single (g.arrowCongr (Equiv.refl Bool)) x (1 : ℂ)

def action : Perm I →* Module.End ℂ (Space I) where
  toFun := linear I
  map_one' := by
    refine (basis I).ext fun x => ?_
    rw [linear_basis, Module.End.one_apply]
    rfl
  map_mul' g h := by
    refine (basis I).ext fun x => ?_
    rw [linear_basis, Module.End.mul_apply, linear_basis, linear_basis]
    rfl

theorem act (g : Perm I) (x : I → Bool) :
    action I g (basis I x) = basis I (x ∘ (g⁻¹ : Perm I)) :=
  linear_basis I g x

theorem unitary : SpinCharacter.Preserves (action I) :=
  fun g x y => (reindex I g).inner_map_map x y

assert_kernel_only orthonormal
assert_kernel_only act
assert_kernel_only unitary

end TetraStereo.Combinatorics.SpinReturn.Binary

