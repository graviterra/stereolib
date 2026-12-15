import TetraStereo.Combinatorics.UniversalAtlasExchangeBase
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Symmetric exchange of two labelled tetrahedral frames

Store the labels as homogeneous coordinate columns. Cramer's rule
then identifies each one-column substitution with a matrix entry.
Taking a diagonal entry of the product of the two change-of-frame
matrices gives an exchange identity, even if a determinant vanishes.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip
noncomputable section

variable {I : Type} (p : I → V)

private def frame (q : Quad I) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (Fin.cons 1 (p (q j)) : Fin 4 → ℝ) i

private theorem frame_det (q : Quad I) : (frame p q).det = volume p q := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton,Fin.default_eq_zero,
    Matrix.det_fin_three,Matrix.submatrix_apply,frame,
    Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,Fin.val_succ,Fin.val_zero,volume,
    volumeAt,det,PiLp.sub_apply]
  ring!

theorem volume_injective {q : Quad I} (h : volume p q ≠ 0) : Function.Injective q := by
  intro i j e
  by_contra ne
  apply h
  rw [← frame_det]
  apply Matrix.det_zero_of_column_eq ne
  intro a
  simp [frame,e]

private theorem replace (q r : Quad I) (i k : Fin 4) :
    volume p (Function.update q i (r k)) = ((frame p q).adjugate * frame p r) i k := by
  let y := fun a => frame p r a k
  have eq : frame p (Function.update q i (r k)) = (frame p q).updateCol i y := by
    ext a b
    by_cases e : b = i
    · subst b
      rw [Matrix.updateCol_self]
      simp [frame,y]
    rw [Matrix.updateCol_ne e]
    simp [frame,e]
  rw [← frame_det,eq,← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
  rfl

theorem exchange_identity (q r : Quad I) (k : Fin 4) :
    ∑ i, volume p (Function.update r k (q i)) * volume p (Function.update q i (r k)) =
      volume p q * volume p r := by
  have eq (A B : Matrix (Fin 4) (Fin 4) ℝ) :
      B.adjugate * A * (A.adjugate * B) = A.det • (B.det • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc A,Matrix.mul_adjugate,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,Matrix.adjugate_mul]
  simp only [replace]
  rw [← Matrix.mul_apply,eq,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply_eq,
    smul_eq_mul,smul_eq_mul,mul_one,frame_det,frame_det]

theorem exchange_slot {q r : Quad I} (hq : volume p q ≠ 0) (hr : volume p r ≠ 0) (k : Fin 4) :
    ∃ i, volume p (Function.update q i (r k)) ≠ 0 ∧ volume p (Function.update r k (q i)) ≠ 0 := by
  have h := mul_ne_zero hq hr
  rw [← exchange_identity p q r k] at h
  obtain ⟨i,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,right_ne_zero_of_mul nz,left_ne_zero_of_mul nz⟩

assert_kernel_only volume_injective
assert_kernel_only exchange_identity
assert_kernel_only exchange_slot
end
end TetraStereo.Combinatorics.UniversalStereo.Atlas
