import TetraStereo.KernelOnly
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Nat.Cast.Commute
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A rational change of basis for the triangle

In a representation of a triangle, let L denote the rotation and R a reflection.
A single polynomial W in L reverses the triangle perturbation X and preserves
every background and observable commuting with L. Conjugation transports the
reflection to (2P - 1)R, where P averages the three rotations.

The identities work in any algebra over a field of characteristic zero.
Only the relation R L = L² R is needed of R, even without R² = 1.
-/

noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Triangle

variable {A : Type*} [Ring A]

/-- The intertwiner is independent of the Hamiltonian and of the reflection. -/
def W (L : A) : A := 1 + 4 * L - 2 * L ^ 2

theorem W_commute {L C : A} (h : Commute L C) : Commute (W L) C :=
  ((Commute.one_left C).add_left ((Commute.ofNat_left 4 C).mul_left h)).sub_left
    ((Commute.ofNat_left 2 C).mul_left (h.pow_left 2))

private theorem reverse_sq {L R : A} (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R) :
    R * L ^ 2 = L * R := by
  calc
    R * L ^ 2 = (R * L) * L := by rw [sq, mul_assoc]
    _ = L ^ 2 * (R * L) := by rw [hR, mul_assoc, hR]
    _ = L ^ 3 * L * R := by rw [hR]; noncomm_ring
    _ = L * R := by rw [hL, one_mul]

private theorem W_numerator (L : A) (hL : L ^ 3 = 1) :
    W L * (1 + 2 * L ^ 2) = 9 := by
  have aux (u : A) : W L * (1 + 2 * L ^ 2) * u =
      9 * u + (8 - 4 * L) * (L ^ 3 - 1) * u := by
    unfold W
    noncomm_ring
  simpa [hL] using aux 1

variable (k : Type*) [Field k] [CharZero k] [Algebra k A]

def Winv (L : A) : A := (1 / 9 : k) • (1 + 2 * L ^ 2)

/-- Rotation average. -/
def P (L : A) : A := (1 / 3 : k) • (1 + L + L ^ 2)

/-- Contrast of the two equivalent edges with the distinguished edge. -/
def X (L R : A) : A := (1 / 4 : k) • (R * L + R * L ^ 2 - 2 * R)

omit [CharZero k] in
theorem L_mul_P {L : A} (hL : L ^ 3 = 1) : L * P k L = P k L := by
  rw [P, mul_smul_comm, mul_add, mul_add, mul_one, ← pow_succ' L 2, hL, ← sq,
    add_comm (L + L ^ 2), add_assoc]

/-- The average fixes precisely the rotation-invariant elements. -/
theorem P_fixed {L : A} (hL : L ^ 3 = 1) (a : A) :
    P k L * a = a ↔ L * a = a := by
  constructor
  · intro ha
    calc
      L * a = L * (P k L * a) := by rw [ha]
      _ = a := by rw [← mul_assoc, L_mul_P k hL, ha]
  · intro ha
    rw [P, smul_mul_assoc, add_mul, add_mul, one_mul, sq, mul_assoc, ha, ha,
        show a + a + a = 3 * a by noncomm_ring,
        show (3 : A) * a = (3 : k) • a by simp [Algebra.smul_def, map_ofNat], smul_smul]
    norm_num

theorem P_sq {L : A} (hL : L ^ 3 = 1) : P k L ^ 2 = P k L := by
  rw [sq, P_fixed k hL, L_mul_P k hL]

omit [CharZero k] in
theorem P_commute_R {L R : A} (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R) :
    Commute (P k L) R := by
  rw [Commute, SemiconjBy, P, smul_mul_assoc, mul_smul_comm, mul_add, mul_add,
    reverse_sq hL hR, hR]
  congr 1
  noncomm_ring

omit [CharZero k] in
theorem X_mul_P {L : A} (hL : L ^ 3 = 1) (R : A) : X k L R * P k L = 0 := by
  rw [X, smul_mul_assoc, sub_mul, add_mul, sq]
  simp only [mul_assoc, L_mul_P k hL, two_mul, add_mul, sub_self, smul_zero]

omit [CharZero k] in
theorem P_mul_X {L R : A} (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R) :
    P k L * X k L R = 0 := by
  have h : Commute L (P k L) :=
    ((Commute.one_right L).add_right (Commute.refl L) |>.add_right
      ((Commute.refl L).pow_right 2)).smul_right _
  have hPR := P_commute_R k hL hR
  have hPX : Commute (P k L) (X k L R) :=
    ((hPR.mul_right h.symm).add_right (hPR.mul_right (h.symm.pow_right 2))
      |>.sub_right ((Commute.ofNat_right _ 2).mul_right hPR)).smul_right _
  rw [hPX.eq, X_mul_P k hL]

private theorem ninth (a : A) : (1 / 9 : k) • (9 * a) = a := by
  rw [show (9 : A) * a = (9 : k) • a by simp [Algebra.smul_def, map_ofNat], smul_smul]
  norm_num

theorem W_mul_Winv {L : A} (hL : L ^ 3 = 1) : W L * Winv k L = 1 := by
  rw [Winv, mul_smul_comm, W_numerator L hL]
  simpa using ninth k (1 : A)

theorem Winv_mul_W {L : A} (hL : L ^ 3 = 1) : Winv k L * W L = 1 := by
  have h : Commute (W L) (Winv k L) := W_commute
    (((Commute.one_right L).add_right ((Commute.ofNat_right L 2).mul_right
      ((Commute.refl L).pow_right 2))).smul_right _)
  rw [← h.eq, W_mul_Winv k hL]

theorem W_conjugate_fixed {L C : A} (hL : L ^ 3 = 1) (h : Commute L C) :
    W L * C * Winv k L = C := by
  rw [(W_commute h).eq, mul_assoc, W_mul_Winv k hL, mul_one]

theorem W_conjugate_R {L R : A} (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R) :
    W L * R * Winv k L = (2 * P k L - 1) * R := by
  have rev : R * (1 + 2 * L ^ 2) = R + 2 * (L * R) := by
    rw [← reverse_sq hL hR]
    noncomm_ring
  have poly : W L * (R + 2 * (L * R)) =
      6 * ((1 + L + L ^ 2) * R) - 9 * R - 4 * ((L ^ 3 - 1) * R) := by
    unfold W
    noncomm_ring
  rw [Winv, mul_smul_comm, mul_assoc, rev, poly, hL, sub_self, zero_mul, mul_zero,
    sub_zero, smul_sub, ninth, sub_mul, one_mul, P, mul_assoc, smul_mul_assoc]
  rw [show ∀ a : A, (6 : A) * a = (6 : k) • a by intro a; simp [Algebra.smul_def, map_ofNat],
      show ∀ a : A, (2 : A) * a = (2 : k) • a by intro a; simp [Algebra.smul_def, map_ofNat],
      smul_smul, smul_smul]
  norm_num

theorem W_conjugate_X {L R : A} (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R) :
    W L * X k L R * Winv k L = -X k L R := by
  have rev : R * W L = R + 4 * (L ^ 2 * R) - 2 * (L * R) := by
    rw [← hR, ← reverse_sq hL hR]
    unfold W
    noncomm_ring
  have anti : W L * (L ^ 2 * R + L * R - 2 * R) =
      -((L ^ 2 * R + L * R - 2 * R) * W L) := by
    rw [sub_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, rev, eq_neg_iff_add_eq_zero]
    calc
      _ = 2 * (L + 2) * (L ^ 3 - 1) * R := by unfold W; noncomm_ring
      _ = _ := by rw [hL]; simp
  rw [X, reverse_sq hL hR, hR, mul_smul_comm, anti, smul_neg, neg_mul,
    smul_mul_assoc, mul_assoc, W_mul_Winv k hL, mul_one]

/-- Similarity for arbitrary rotation-invariant backgrounds. -/
theorem W_conjugate_H {L R H₀ : A} (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R)
    (h₀ : Commute L H₀) (t : k) :
    W L * (H₀ + t • X k L R) * Winv k L = H₀ - t • X k L R := by
  rw [mul_add, add_mul, W_conjugate_fixed k hL h₀, mul_smul_comm, smul_mul_assoc,
    W_conjugate_X k hL hR, smul_neg, sub_eq_add_neg]

/-- The left factorization is independent of the triangle relations. -/
theorem X_eq_left (L R : A) : X k L R = (3 / 4 : k) • (R * (P k L - 1)) := by
  have h : R * L + R * L ^ 2 - 2 * R = R * (1 + L + L ^ 2) - 3 * R := by
    noncomm_ring
  rw [X, h, P, mul_sub, mul_one, mul_smul_comm, smul_sub, smul_sub,
      show (3 : A) * R = (3 : k) • R by simp [Algebra.smul_def, map_ofNat],
      smul_smul, smul_smul]
  norm_num

theorem X_eq {L R : A} (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R) :
    X k L R = (3 / 4 : k) • ((P k L - 1) * R) := by
  rw [X_eq_left, mul_sub, sub_mul, mul_one, one_mul, (P_commute_R k hL hR).eq]

/-- Twisting before subtraction isolates the complement of the rotation
average. Cancellation itself uses only the involution, with no condition on
the background or the rotation. -/
theorem twisted_difference {R : A} (hRR : R ^ 2 = 1) (L H₀ : A) (t : k) :
    R * (H₀ + t • X k L R) - R * (H₀ - t • X k L R) =
      (3 * t / 2 : k) • (P k L - 1) := by
  rw [mul_add, mul_sub, show ∀ a b : A, a + b - (a - b) = b + b by intros; abel,
    mul_smul_comm, X_eq_left, mul_smul_comm, ← mul_assoc, ← sq, hRR,
    one_mul, smul_smul, ← add_smul]
  congr 1
  ring

assert_kernel_only W_commute
assert_kernel_only L_mul_P
assert_kernel_only P_fixed
assert_kernel_only P_sq
assert_kernel_only P_commute_R
assert_kernel_only X_mul_P
assert_kernel_only P_mul_X
assert_kernel_only W_mul_Winv
assert_kernel_only Winv_mul_W
assert_kernel_only W_conjugate_fixed
assert_kernel_only W_conjugate_R
assert_kernel_only W_conjugate_X
assert_kernel_only W_conjugate_H
assert_kernel_only X_eq_left
assert_kernel_only X_eq
assert_kernel_only twisted_difference

end TetraStereo.Combinatorics.SpinReturn.Triangle
