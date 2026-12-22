import TetraStereo.Gaussian.ScalarAlign
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Graviterra — lifting binary frame matrices at every arithmetic depth

The lift takes the digits zero and one. The determinant of the lifted
matrix is odd. Its inverse consequently exists at every depth. Only
the reductions are required to compose as a group.
-/

noncomputable section
namespace Graviterra.Gaussian.Align

open Shear
variable {n : ℕ}

def digits (n : ℕ) (A : Residue) : Mat (depth n) :=
  Matrix.of fun i j => ((A i j).val : R (depth n))

theorem reduces (n : ℕ) (A : Residue) : (Frame.reduce n).mapMatrix (digits n A) = A := by
  ext i j
  change Frame.reduce n ((A i j).val : R (depth n)) = A i j
  rw [map_natCast,ZMod.natCast_zmod_val]

theorem odd {a : R (depth n)} (h : Frame.reduce n a ≠ 0) : IsUnit a := by
  have e : (a.val : ZMod 2) ≠ 0 := by
    rw [← map_natCast (Frame.reduce n),ZMod.natCast_zmod_val]
    exact h
  rw [← ZMod.natCast_zmod_val a,ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  apply (ZMod.isUnit_iff_coprime _ _).mp
  rw [(Binary.bit _).resolve_left e]
  exact isUnit_one

theorem invertible (n : ℕ) {A B : Residue} (h : A * B = 1) : IsUnit (digits n A).det := by
  apply odd
  rw [RingHom.map_det,reduces]
  exact Matrix.det_ne_zero_of_right_inverse h

def raised (n : ℕ) {A B : Residue} (h : A * B = 1) : Frame (depth n) where
  basis := digits n A
  dual := (digits n A)⁻¹
  right := Matrix.mul_nonsing_inv _ (invertible n h)
  left := Matrix.nonsing_inv_mul _ (invertible n h)

theorem reducing (n : ℕ) {A B : Residue} (h : A * B = 1) :
    (raised n h).parity = B := by
  have a := congrArg ((Frame.reduce n).mapMatrix (m := Site)) (raised n h).left
  rw [map_mul,map_one] at a
  change (raised n h).parity * (Frame.reduce n).mapMatrix (digits n A) = 1 at a
  rw [reduces] at a
  exact left_inv_eq_right_inv a h

theorem combined (F G : Frame (depth n)) :
    (combine F G).parity = G.parity * F.parity :=
  map_mul ((Frame.reduce n).mapMatrix (m := Site)) _ _

#print axioms reduces
#print axioms invertible
#print axioms reducing
#print axioms combined

end Graviterra.Gaussian.Align
end
