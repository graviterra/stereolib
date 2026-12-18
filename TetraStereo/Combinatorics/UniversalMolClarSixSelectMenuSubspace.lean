import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanHopf
import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuBound

/-! # A prescribed-dimensional space in a common real kernel
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {J H T : Type*} [Fintype J] [Fintype T] {p : ℕ}

def pad (p n : ℕ) : RVec (Fin p) →ₗ[ℝ] RVec (Fin n) :=
  LinearMap.pi fun i => if h : i.val < p then LinearMap.proj ⟨i.val,h⟩ else 0

theorem pad_inj {p n : ℕ} (h : p ≤ n) : Function.Injective (pad p n) := by
  intro x y e
  funext i
  simpa [pad,i.isLt] using congrFun e (Fin.castLE h i)

theorem subspace (D : Submodule ℝ (RVec J)) (m : p ≤ Module.finrank ℝ D) :
    ∃ U : RVec (Fin p) →ₗ[ℝ] RVec J, Function.Injective U ∧ ∀ x, U x ∈ D := by
  let e := (Module.finBasis ℝ D).equivFun.symm
  let U := e.toLinearMap.comp (pad p (Module.finrank ℝ D))
  exact ⟨D.subtype.comp U,D.subtype_injective.comp (e.injective.comp (pad_inj m)),
    fun x => (U x).property⟩

theorem kernel_space (V : RVec J →ₗ[ℝ] RVec H) (L : T → RVec H →ₗ[ℝ] ℝ)
    (h : p + Fintype.card T ≤ Fintype.card J) :
    ∃ U : RVec (Fin p) →ₗ[ℝ] RVec J, Function.Injective U ∧
      ∀ x t, L t (V (U x)) = 0 := by
  let f := (LinearMap.pi L).comp V
  have d := f.finrank_range_add_finrank_ker
  have b := (LinearMap.range f).finrank_le
  rw [Module.finrank_pi] at d b
  obtain ⟨U,j,u⟩ := subspace (LinearMap.ker f) (p := p) (by omega)
  exact ⟨U,j,fun x t => congrFun (LinearMap.mem_ker.mp (u x)) t⟩

assert_kernel_only kernel_space
end
end TetraStereo.Clar.Six.Menu
