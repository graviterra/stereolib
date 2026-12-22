import TetraStereo.KernelOnly
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Signed triangle transport forces a fractional linear recurrence. -/
namespace TetraStereo.Four.Rotate
noncomputable section
open Finset
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 900000

/-- Slopes, intercepts and the two signed triangle coordinates after i rotations. -/
structure Signed (A B P M : ℕ → K) : Prop where
  nz : ∀ i, A i ≠ 0
  usable : ∀ i, P i ≠ 0
  sameZero : ∀ i, B i = 0 → B (i+1) = 0
  pos : ∀ i, A i * P i + B i = P (i+1)
  neg : ∀ i, A i * M i + B i = M (i+1)
  plus : ∀ i, A (i+1) * P i + B (i+1) = P (i+1)
  minus : ∀ i, A (i+1) * M i - B (i+1) = M (i+1)

variable {A B P M : ℕ → K}

omit [CharZero K] in
theorem Signed.nonzero (s : Signed A B P M) (vary : ∀ i, A i ≠ A (i+1)) (i : ℕ) :
    B i ≠ 0 := by
  intro e
  have h := (s.pos i).trans (s.plus i).symm
  rw [e,s.sameZero i e,add_zero,add_zero] at h
  exact vary i (mul_right_cancel₀ (s.usable i) h)

theorem signed_step {a b c u v w x y : K}
    (ap : a*x+u = b*x+v) (am : a*y+u = b*y-v)
    (bp : b*(a*x+u)+v = c*(a*x+u)+w)
    (bm : b*(a*y+u)+v = c*(a*y+u)-w)
    (ab : a ≠ b) (nb : b ≠ 0) (nu : u ≠ 0) (nv : v ≠ 0) :
    a*v/u = b*w/v ∧ b+v/u = c+w/v := by
  have f : (b-c)*b*u = (a-b)*v := by
    linear_combination (b-c)*a/2 * ap + (b-c)*a/2 * am - (a-b)/2 * bp - (a-b)/2 * bm
  have g : (b-c)*a*v = (a-b)*w := by
    linear_combination -(b-c)*a/2 * ap + (b-c)*a/2 * am + (a-b)/2 * bp - (a-b)/2 * bm
  have d : a*v*v = b*w*u := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ab)
    linear_combination b*u*g - a*v*f
  constructor
  · rw [div_eq_div_iff nu nv,d]
  · field_simp
    apply mul_left_cancel₀ nb
    linear_combination v*f + d

theorem Signed.constants (s : Signed A B P M) (vary : ∀ i, A i ≠ A (i+1)) (i : ℕ) :
    A i * B (i+1) / B i = A 0 * B 1 / B 0 ∧
    A (i+1) + B (i+1) / B i = A 1 + B 1 / B 0 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have e := signed_step ((s.pos i).trans (s.plus i).symm)
      ((s.neg i).trans (s.minus i).symm)
      (w := B (i+2)) (c := A (i+2))
      (by rw [s.pos i,s.pos (i+1),s.plus (i+1)])
      (by rw [s.neg i,s.neg (i+1),s.minus (i+1)])
      (vary i) (s.nz _) (s.nonzero vary _) (s.nonzero vary _)
    exact ⟨e.1.symm.trans ih.1, e.2.symm.trans ih.2⟩

theorem Signed.recurrence (s : Signed A B P M) (vary : ∀ i, A i ≠ A (i+1)) :
    ∃ c d : K, (∀ i, A i * A (i+1) = c * A i - d) ∧
      (∀ i, A i * B (i+1) = d * B i) ∧ B 0 ≠ 0 := by
  refine ⟨A 1 + B 1 / B 0,A 0 * B 1 / B 0,fun i => ?_,fun i => ?_,s.nonzero vary 0⟩
  · rw [← (s.constants vary i).1,← (s.constants vary i).2]
    ring
  exact (div_eq_iff (s.nonzero vary i)).mp (s.constants vary i).1

omit [CharZero K] in
theorem telescope_affine {d : K} (e : ∀ i, A i * B (i+1) = d * B i) (n : ℕ) :
    (∏ i ∈ range n, A i) * B n = d^n * B 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_assoc,e,mul_left_comm,ih,pow_succ',mul_assoc]

theorem Signed.periodic {n : ℕ} {v : K} (s : Signed A B P M)
    (vary : ∀ i, A i ≠ A (i+1)) (prod : (∏ i ∈ range n, A i) = v)
    (sign : B n = v * B 0) :
    ∃ c d : K, (∀ i, A i * A (i+1) = c * A i - d) ∧ d^n = v^2 := by
  obtain ⟨c,d,h,e,b⟩ := s.recurrence vary
  refine ⟨c,d,h,mul_right_cancel₀ b ?_⟩
  rw [← telescope_affine e,prod,sign,sq,mul_assoc]

assert_kernel_only Signed.nonzero
assert_kernel_only signed_step
assert_kernel_only Signed.constants
assert_kernel_only Signed.recurrence
assert_kernel_only telescope_affine
assert_kernel_only Signed.periodic
#print axioms Signed.periodic
end
end TetraStereo.Four.Rotate
