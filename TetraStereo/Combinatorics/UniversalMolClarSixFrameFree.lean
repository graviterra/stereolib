import TetraStereo.Combinatorics.UniversalMolClarSixFrameCompletion
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.EuclideanDomain

/-! # Cancellation of common factors and expansion preserve independence
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {P Q H : ℂ[X]}

theorem free_of_relation (e : ∀ a b : ℂ, C a * P = C b * Q → a = 0 ∧ b = 0) :
    Free P Q := by
  by_contra! h
  unfold Free at h
  push Not at h
  have v (j : ℕ) : C (Q.coeff j) * P = C (P.coeff j) * Q := by
    ext i
    rw [coeff_C_mul,coeff_C_mul,mul_comm (Q.coeff j),mul_comm (P.coeff j)]
    exact sub_eq_zero.mp (h i j)
  have a : P = 0 := by ext j;rw [(e _ _ (v j)).2,coeff_zero]
  exact one_ne_zero (e 1 0 (by simp [a])).1

theorem proportional_left (h : ¬ Free P Q) (q : Q ≠ 0) :
    ∃ c : ℂ, P = C c * Q := by
  obtain ⟨j,e⟩ : ∃ j, Q.coeff j ≠ 0 := by
    by_contra! u
    exact q (by ext j; rw [u,coeff_zero])
  refine ⟨P.coeff j / Q.coeff j,?_⟩
  ext i
  have b := sub_eq_zero.mp (not_ne_iff.mp (fun r => h ⟨i,j,r⟩))
  rw [coeff_C_mul,div_mul_eq_mul_div,eq_div_iff e,mul_comm (P.coeff j)]
  exact b

theorem Free.symm (h : Free P Q) : Free Q P :=
  free_of_relation fun _ _ u => (h.relation u.symm).symm

theorem Free.cancel (h : Free (H*P) (H*Q)) : Free P Q := by
  refine free_of_relation fun a b e => h.relation ?_
  rw [mul_left_comm,mul_left_comm (C b),e]

theorem Free.contract (h : Free (Polynomial.expand ℂ 2 P) (Polynomial.expand ℂ 2 Q)) : Free P Q := by
  refine free_of_relation fun a b e => h.relation ?_
  simpa using congrArg (Polynomial.expand ℂ 2) e

theorem Free.detect (h : Free P Q) : ∃ z w, secant P Q z w ≠ 0 := by
  by_contra! t
  have a : P = 0 := by
    apply Polynomial.funext
    intro z
    have u : C (P.eval z) * Q = C (Q.eval z) * P := by
      apply Polynomial.funext
      intro w
      rw [eval_mul,eval_mul,eval_C,eval_C]
      exact sub_eq_zero.mp (t z w)
    rw [(h.relation u.symm).2,eval_zero]
  exact h.nonzero.1 a

assert_kernel_only Free.contract
assert_kernel_only Free.detect
end
end TetraStereo.Clar.Six.Frame
