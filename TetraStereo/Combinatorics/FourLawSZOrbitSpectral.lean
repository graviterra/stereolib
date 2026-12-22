import TetraStereo.Combinatorics.FourLawSZOrbit
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Rigidity of periodic fractional linear recurrences. We use a scalar
telescoping identity in place of diagonalization of the projective matrix. -/
namespace TetraStereo.Four.Rotate
noncomputable section
open Finset
variable {K : Type*} [Field K] {A : ℕ → K} {n : ℕ} {c d z : K}
set_option maxHeartbeats 900000

/-- Every root of the characteristic quadratic is an nth root of one. -/
theorem orbit_root (r : ∀ i, A i * A (i+1) = c * A i - d)
    (live : A 0 ≠ 0) (moved : A 0 ≠ A 1)
    (last : A n = A 0) (norm : (∏ i ∈ range n, A i) = 1)
    (root : z^2 - c*z + d = 0) : z^n = 1 := by
  have step (i : ℕ) : A i * (A (i+1) - (c-z)) = z * (A i - (c-z)) := by
    linear_combination r i - root
  have distinct : A 0 - (c-z) ≠ 0 := by
    intro e
    have h := step 0
    rw [e,mul_zero] at h
    have j := (mul_eq_zero.mp h).resolve_left live
    exact moved ((sub_eq_zero.mp e).trans (sub_eq_zero.mp j).symm)
  have e := telescope_affine (B := fun i => A i - (c-z)) step n
  rw [last,norm] at e
  exact mul_right_cancel₀ distinct e.symm

/-- When the two eigenvalues both equal one the partial products form
an arithmetic progression. A moving slope cannot close up. -/
theorem no_parabolic [CharZero K] (hn : 0 < n)
    (r : ∀ i, A i * A (i+1) = 2 * A i - 1)
    (live : A 0 ≠ 0) (moved : A 0 ≠ A 1)
    (norm : (∏ i ∈ range n, A i) = 1) : False := by
  let X (i : ℕ) := ∏ j ∈ range i, A j
  have step (i : ℕ) : X (i+1) = X i * A i := prod_range_succ _ _
  have lin (i : ℕ) : X (i+2) = 2 * X (i+1) - X i := by
    rw [step (i+1),step i,mul_assoc,r]
    ring
  have form (i : ℕ) : X i = 1 + (i : K)*(A 0-1) := by
    induction i using Nat.twoStepInduction with
    | zero => simp [X]
    | one => simp [X]
    | more i ih ih' =>
      rw [lin,ih,ih']
      push_cast
      ring
  have e := form n
  change X n = 1 at norm
  rw [norm] at e
  have one : A 0 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (n : K)*(A 0-1) = 0 by linear_combination -e)).resolve_left
      (Nat.cast_ne_zero.mpr hn.ne'))
  apply moved
  apply mul_left_cancel₀ live
  rw [r,one]
  ring

/-- Construct the forbidden quadratic root in any algebraically closed
overfield. The two roots cannot both be one. -/
theorem quadratic_orbit [CharZero K] [IsAlgClosed K] (hn : 0 < n)
    (r : ∀ i, A i * A (i+1) = c*A i - d)
    (live : A 0 ≠ 0) (moved : A 0 ≠ A 1)
    (last : A n = A 0) (norm : (∏ i ∈ range n, A i) = 1) :
    ∃ u : K, u^n = 1 ∧ u ≠ 1 ∧ u^2 - c*u + d = 0 := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (c^2-4*d) (by decide : 0 < 2)
  let x := (c+v)/2
  let y := (c-v)/2
  have rx : x^2-c*x+d = 0 := by unfold x; linear_combination hv/4
  have ry : y^2-c*y+d = 0 := by unfold y; linear_combination hv/4
  by_cases px : x = 1
  · by_cases py : y = 1
    · have hc : c = 2 := by unfold x at px; unfold y at py; linear_combination px + py
      have hd : d = 1 := by rw [px,hc] at rx; linear_combination rx
      rw [hc,hd] at r
      exact (no_parabolic hn r live moved norm).elim
    exact ⟨y,orbit_root r live moved last norm ry,py,ry⟩
  exact ⟨x,orbit_root r live moved last norm rx,px,rx⟩

/-- A two-cycle for the second iterate forces trace squared over determinant
to be two. -/
theorem trace_four {a b x y : K}
    (ab : a*b = c*a-d) (bx : b*x = c*b-d)
    (xy : x*y = c*x-d) (ya : y*a = c*y-d)
    (diff : a ≠ x) : c^2 = 2*d := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr diff)
  linear_combination (x-c)*ab - a*bx - (a-c)*xy + x*ya

/-- The order-eight obstruction in the field of the real coefficients. -/
theorem Signed.square_two [LinearOrder K] [IsStrictOrderedRing K]
    {B P M : ℕ → K} (s : Signed A B P M) (vary : ∀ i, A i ≠ A (i+1))
    (last : A 4 = A 0) (prod : (∏ i ∈ range 4, A i) = -1)
    (neg : B 4 = -B 0) : ∃ c : K, c^2 = 2 := by
  obtain ⟨c,d,r,pow⟩ := s.periodic vary prod (by simpa using neg)
  have split := r 3
  change A 3 * A 4 = _ at split
  rw [last] at split
  have diff : A 0 ≠ A 2 := by
    intro bad
    have same : A 1 = A 3 := by
      apply mul_left_cancel₀ (s.nz 0)
      have eq := r 2
      change A 2 * A 3 = _ at eq
      rw [← bad] at eq
      exact (r 0).trans eq.symm
    simp only [prod_range_succ,prod_range_zero,one_mul,← bad,← same] at prod
    have : (A 0*A 1)^2 = -1 := by linear_combination prod
    exact (not_lt_of_ge (sq_nonneg (A 0*A 1))) (by rw [this]; exact neg_one_lt_zero)
  have e := trace_four (r 0) (r 1) (r 2) split diff
  have hd : 0 ≤ d := by nlinarith [sq_nonneg c]
  have one : d = 1 := by
    have t : (d^2)^2 = 1^2 := by linear_combination pow
    have t' := (sq_eq_sq₀ (sq_nonneg d) zero_le_one).mp t
    exact (sq_eq_sq₀ hd zero_le_one).mp (by simpa using t')
  exact ⟨c,by rw [e,one,mul_one]⟩

assert_kernel_only orbit_root
assert_kernel_only no_parabolic
assert_kernel_only quadratic_orbit
assert_kernel_only trace_four
assert_kernel_only Signed.square_two
#print axioms Signed.square_two
#print axioms quadratic_orbit
end
end TetraStereo.Four.Rotate
