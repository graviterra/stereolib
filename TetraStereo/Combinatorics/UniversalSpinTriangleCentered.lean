import TetraStereo.Combinatorics.UniversalSpinTriangleMap
import Mathlib.Tactic.Module

/-!
# Simultaneous reversal of centered triangle weights

The same W reverses every deviation in the plane x + y + z = 0.
The rotation-fixed component gives the exact obstruction off that plane.
The background may couple the triangle to other degrees of freedom,
provided it commutes with the rotation.
-/

noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Triangle

variable {A k : Type*} [Ring A] [Field k] [Algebra k A]

/-- The three edge weights, in the order R, RL, RL². -/
def D (L R : A) (x y z : k) : A := x • R + y • (R * L) + z • (R * L ^ 2)

/-- Each weighted sum still intertwines the rotation and its square. -/
theorem D_reverse {L R : A} (hR : R * L = L ^ 2 * R) (x y z : k) :
    D L R x y z * L = L ^ 2 * D L R x y z := by
  let B := x • (1 : A) + y • L + z • L ^ 2
  have hB : Commute L B :=
    (((Commute.one_right L).smul_right x).add_right ((Commute.refl L).smul_right y)).add_right
      (((Commute.refl L).pow_right 2).smul_right z)
  have hD : D L R x y z = R * B := by
    simp only [D, B, mul_add, mul_smul_comm, mul_one]
  rw [hD, mul_assoc, ← hB.eq, ← mul_assoc, hR, mul_assoc]

/-- The rotation average retains only the sum of the weights. -/
theorem D_mul_P {L : A} (hL : L ^ 3 = 1) (R : A) (x y z : k) :
    D L R x y z * P k L = (x + y + z) • (R * P k L) := by
  simp only [D, add_mul, smul_mul_assoc, sq, mul_assoc, L_mul_P k hL, add_smul]

variable [CharZero k]

/-- Conjugation keeps the mean and negates the centered deviation. -/
theorem W_conjugate_D {L R : A} (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R)
    (x y z : k) :
    W L * D L R x y z * Winv k L = 2 * ((x + y + z) • (R * P k L)) - D L R x y z := by
  have hD := D_reverse hR x y z
  rw [W_conjugate_R k hL hD, sub_mul, one_mul, mul_assoc, (P_commute_R k hL hD).eq,
    D_mul_P hL]

/-- A nonzero sum can reverse only when the fixed component is invisible. -/
theorem W_negates_D_iff {L R : A} (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R)
    (x y z : k) :
    W L * D L R x y z * Winv k L = -D L R x y z ↔ x + y + z = 0 ∨ R * P k L = 0 := by
  rw [W_conjugate_D hL hR, sub_eq_add_neg, add_eq_right,
    show ∀ a : A, (2 : A) * a = (2 : k) • a by intro a; simp [Algebra.smul_def, map_ofNat],
    smul_eq_zero, smul_eq_zero]
  norm_num

theorem W_conjugate_centered {L R : A} {x y z : k} (hL : L ^ 3 = 1)
    (hR : R * L = L ^ 2 * R) (hc : x + y + z = 0) :
    W L * D L R x y z * Winv k L = -D L R x y z :=
  (W_negates_D_iff hL hR x y z).mpr (.inl hc)

/-- A single similarity works for the entire centered plane. -/
theorem W_conjugate_centered_H {L R H₀ : A} {x y z : k} (hL : L ^ 3 = 1)
    (hR : R * L = L ^ 2 * R) (h₀ : Commute L H₀) (hc : x + y + z = 0) :
    W L * (H₀ + D L R x y z) * Winv k L = H₀ - D L R x y z := by
  rw [mul_add, add_mul, W_conjugate_fixed k hL h₀,
    W_conjugate_centered hL hR hc, sub_eq_add_neg]

/-- The two scalar coefficients of the square are the squared sum and
three halves of the squared distance from the diagonal. -/
theorem D_sq {L R : A} (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R)
    (hRR : R ^ 2 = 1) (x y z : k) :
    D L R x y z ^ 2 = (x + y + z) ^ 2 • P k L +
      ((3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2) / 2) • (1 - P k L) := by
  have rr : R * R = 1 := by rwa [← sq]
  have rlr : R * L * R = L ^ 2 := by rw [hR, mul_assoc, rr, mul_one]
  have rllr : R * L ^ 2 * R = L := by rw [mul_assoc, ← hR, ← mul_assoc, rr, one_mul]
  have ll : L * L = L ^ 2 := (sq L).symm
  have lll : L ^ 2 * L = 1 := by rw [← pow_succ, hL]
  have lll' : L * L ^ 2 = 1 := by rw [← pow_succ', hL]
  have llll : L ^ 2 * L ^ 2 = L := by rw [← pow_add, pow_succ, hL, one_mul]
  rw [sq, D]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc, rr, rlr, rllr,
    ll, lll, lll', llll, one_mul, P]
  module

/-- On the centered plane only the squared radius remains in the square. -/
theorem D_centered_sq {L R : A} {x y z : k} (hL : L ^ 3 = 1)
    (hR : R * L = L ^ 2 * R) (hRR : R ^ 2 = 1) (hc : x + y + z = 0) :
    D L R x y z ^ 2 = (3 * (x ^ 2 + y ^ 2 + z ^ 2) / 2) • (1 - P k L) := by
  rw [D_sq hL hR hRR, hc]
  simp

assert_kernel_only D_reverse
assert_kernel_only D_mul_P
assert_kernel_only W_conjugate_D
assert_kernel_only W_negates_D_iff
assert_kernel_only W_conjugate_centered
assert_kernel_only W_conjugate_centered_H
assert_kernel_only D_sq
assert_kernel_only D_centered_sq

end TetraStereo.Combinatorics.SpinReturn.Triangle
