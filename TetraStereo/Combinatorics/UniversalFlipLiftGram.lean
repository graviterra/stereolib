import TetraStereo.Combinatorics.UniversalShapeRigid
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The four-site anchored Gram matrix from squared distances

The last three sites are expressed relative to site zero. The
determinant of this matrix is the square of the oriented triple product.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Shape

open HexagonStrip HexagonOrbit
open scoped InnerProductSpace

noncomputable section

def gramOf (s : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (s 0 i.succ + s 0 j.succ - s i.succ j.succ) / 2

theorem gramOf_eq (p : Fin 4 → V) :
    gramOf (fun i j => ‖p i-p j‖^2) =
      Matrix.gram ℝ (fun i : Fin 3 => p i.succ - p 0) := by
  ext i j
  rw [gramOf,Matrix.of_apply,Matrix.gram_apply,norm_sub_rev (p 0) (p i.succ),
    norm_sub_rev (p 0) (p j.succ)]
  have e := norm_sub_sq_real (p i.succ-p 0) (p j.succ-p 0)
  rw [sub_sub_sub_cancel_right] at e
  linarith only [e]

theorem gramOf_psd (p : Fin 4 → V) :
    (gramOf (fun i j => ‖p i-p j‖^2)).PosSemidef := by
  rw [gramOf_eq]
  exact Matrix.posSemidef_gram _ _

theorem gramOf_det (p : Fin 4 → V) :
    (gramOf (fun i j => ‖p i-p j‖^2)).det = (volumeAt 0 p 1 2 3)^2 := by
  rw [gramOf_eq,Matrix.det_fin_three,volumeAt,pow_two,mixed_gram]
  simp only [Matrix.gram_apply,show Fin.succ (0 : Fin 3) = 1 by rfl,
    show Fin.succ (1 : Fin 3) = 2 by rfl,show Fin.succ (2 : Fin 3) = 3 by rfl]
  ring

assert_kernel_only gramOf_eq
assert_kernel_only gramOf_psd
assert_kernel_only gramOf_det

end
end TetraStereo.Combinatorics.UniversalStereo.Shape
