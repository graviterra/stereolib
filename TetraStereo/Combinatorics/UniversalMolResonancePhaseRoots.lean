import TetraStereo.Combinatorics.UniversalMolResonancePhaseEnvelope
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Real energies of a finite exchange block

The coordinates in an invariant block need not be orthonormal.
A direct action matrix in those coordinates has real levels exactly
at the real zeros of its shifted determinant. The set is finite even
at a collision of levels.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

variable {n : ℕ}

/-- An unscaled real eigenvalue of the action matrix. -/
def Mode (A : Matrix (Fin n) (Fin n) ℝ) (E : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ ∀ i, (∑ j, A i j * v j) = E * v i

theorem mode_iff_det (A : Matrix (Fin n) (Fin n) ℝ) (E : ℝ) :
    Mode A E ↔ (A - E • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero]
  constructor
  · rintro ⟨v,nz,eq⟩
    exact ⟨v,nz,funext eq⟩
  · rintro ⟨v,nz,eq⟩
    exact ⟨v,nz,congrFun eq⟩

theorem mode_finite (A : Matrix (Fin n) (Fin n) ℝ) : {E | Mode A E}.Finite := by
  apply (Module.End.finite_hasEigenvalue A.mulVecLin).subset
  rintro E ⟨v,nz,eq⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (x := v) ⟨Module.End.mem_eigenspace_iff.mpr (funext eq),nz⟩

theorem mode_one (A : Matrix (Fin 1) (Fin 1) ℝ) : Mode A (A 0 0) := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrFun h 0)
  · intro i
    fin_cases i
    simp

assert_kernel_only mode_iff_det
assert_kernel_only mode_finite
assert_kernel_only mode_one

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
