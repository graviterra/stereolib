import TetraStereo.Combinatorics.UniversalPathDenominator
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Rational matrix gains and the primitive integer denominator

The ordinary least common entry denominator is submultiplicative
for divisibility. Inversion can change it for a general invertible
matrix. Taking the lcm of the two denominators gives a law on the
whole group, and agrees with the ordinary denominator on involutions.
This applies to homogeneous affine reflections including their offsets.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Denominator

variable {n I : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] in
private theorem sum_den (f : n → ℚ) (k : ℕ) (bound : ∀ i, (f i).den ∣ k)
    (s : Finset n) : (∑ i ∈ s, f i).den ∣ k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact dvd_trans (Rat.add_den_dvd_lcm _ _) (Nat.lcm_dvd (bound a) ih)

theorem matrix_mul (A B : Matrix n n ℚ) : (A*B).den ∣ A.den * B.den := by
  apply Matrix.den_dvd_iff.mpr
  intro i j
  rw [Matrix.mul_apply]
  apply sum_den
  intro k
  exact dvd_trans (Rat.mul_den_dvd _ _) (Nat.mul_dvd_mul
    (Matrix.den_dvd_iff.mp (dvd_refl A.den) i k)
    (Matrix.den_dvd_iff.mp (dvd_refl B.den) k j))

omit [DecidableEq n] in
/-- A positive scale dividing a primitive integer matrix is its exact
denominator. In homogeneous coordinates the final diagonal entry of
the integer matrix supplies this scale when the normalized entry is 1. -/
theorem primitive (A : Matrix n n ℚ) (M : Matrix n n ℤ) (k : ℕ) (pos : k ≠ 0)
    (eq : ∀ i j, A i j = (M i j : ℚ) / k)
    (coprime : ∀ t : ℕ, (∀ i j, (t : ℤ) ∣ M i j) → t = 1) :
    A.den = k := by
  have dvd : A.den ∣ k := by
    apply Matrix.den_dvd_iff.mpr
    intro i j
    rw [eq]
    simpa only [Rat.divInt_eq_div,Int.cast_natCast,Int.natCast_dvd_natCast] using
      Rat.den_dvd (M i j) (k : ℤ)
  obtain ⟨r,hr⟩ := dvd
  have one : r = 1 := by
    apply coprime
    intro i j
    refine ⟨A.num i j,?_⟩
    apply Int.cast_injective (α := ℚ)
    have e := (div_eq_iff (Nat.cast_ne_zero.mpr pos : (k : ℚ) ≠ 0)).mp (eq i j).symm
    have a := (div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero : (A.den : ℚ) ≠ 0)).mp
      (A.num_div_den i j)
    rw [e,hr,Nat.cast_mul,← mul_assoc,← a,Int.cast_mul,Int.cast_natCast,mul_comm]
  simpa only [one,mul_one] using hr.symm

abbrev GL (n : Type) [Fintype n] [DecidableEq n] := (Matrix n n ℚ)ˣ

def joint (A : GL n) := Nat.lcm A.val.den (A⁻¹).val.den

theorem joint_law : Law (joint (n := n)) where
  one := by simp [joint,Matrix.den_one]
  inv A := by simp only [joint,inv_inv,Nat.lcm_comm]
  mul A B := by
    unfold joint
    apply Nat.lcm_dvd
    · exact dvd_trans (matrix_mul A.val B.val)
        (Nat.mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _))
    rw [mul_inv_rev,mul_comm]
    exact dvd_trans (matrix_mul (B⁻¹).val (A⁻¹).val)
      (Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))

def involution (A : Matrix n n ℚ) (sq : A*A = 1) : GL n := ⟨A,A,sq,sq⟩

theorem joint_involution (A : Matrix n n ℚ) (sq : A*A = 1) :
    joint (involution A sq) = A.den := Nat.lcm_self _

variable [DecidableEq I] {L : List I}
  (F : I → Matrix n n ℚ) (sq : ∀ i, F i * F i = 1)

def gains (i : I) : GL n := involution (F i) (sq i)

omit [DecidableEq I] in
theorem gains_den : joint ∘ gains F sq = fun i => (F i).den :=
  funext fun i => joint_involution (F i) (sq i)

theorem matrix_closure {u : I → Bool} (test : Excludes (fun i => (F i).den) L) :
    word (gains F sq) L u = 1 ↔ ∀ i ∈ L, u i = false := by
  apply closure_iff joint_law
  rwa [gains_den]

theorem matrix_injective (test : Separates (fun i => (F i).den) L) (cover : ∀ i, i ∈ L) :
    Function.Injective (word (gains F sq) L) := by
  apply injective joint_law _ cover
  rwa [gains_den]

theorem matrix_count [Finite I] (test : Separates (fun i => (F i).den) L)
    (cover : ∀ i, i ∈ L) : Nat.card (Set.range (word (gains F sq) L)) = 2 ^ Nat.card I := by
  apply product_count joint_law _ cover
  rwa [gains_den]

assert_kernel_only matrix_mul
assert_kernel_only primitive
assert_kernel_only joint_law
assert_kernel_only joint_involution
assert_kernel_only gains_den
assert_kernel_only matrix_closure
assert_kernel_only matrix_injective
assert_kernel_only matrix_count
end TetraStereo.Combinatorics.UniversalStereo.Path.Denominator
