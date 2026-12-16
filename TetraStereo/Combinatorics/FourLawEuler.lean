import TetraStereo.Combinatorics.FourLawMoment
import Mathlib.Algebra.Polynomial.FieldDivision

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

open Polynomial

def euler : ℝ[X] →+ ℝ[X] where
  toFun f := X * derivative f
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

theorem diagonal (m : ℕ) :
    euler ((X:ℝ[X])^m) = C (m:ℝ) * X^m := by
  change X * derivative (X^m) = _
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_X_pow,Nat.add_sub_cancel,pow_succ]
    ring

theorem euler_pow (m k : ℕ) :
    (euler^[k] ((X:ℝ[X])^m)).eval 1 = (m:ℝ)^k := by
  have h (i : ℕ) : euler^[i] ((X:ℝ[X])^m) = C ((m:ℝ)^i) * X^m := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ,map_mul C]
      have z := diagonal m
      change X * derivative (X^m) = _ at z
      change X * derivative (C _ * X^m) = _
      rw [derivative_C_mul,← mul_assoc,mul_comm X,mul_assoc,z,mul_assoc]
  simp [h]

theorem zero_test (f : ℝ[X]) (k : ℕ) :
    (∀ j ≤ k, (euler^[j] f).eval 1 = 0) ↔ f = 0 ∨ k < f.rootMultiplicity 1 := by
  induction k generalizing f with
  | zero =>
    by_cases h : f = 0
    · simp [h]
    simp [h,rootMultiplicity_pos h,IsRoot]
  | succ k ih =>
    have a : (∀ j ≤ k+1, (euler^[j] f).eval 1 = 0) ↔
        f.IsRoot 1 ∧ (∀ j ≤ k, (euler^[j] (euler f)).eval 1 = 0) := by
      constructor
      · intro h
        exact ⟨h 0 (Nat.zero_le _),fun j l => by
          rw [← Function.iterate_succ_apply]; exact h _ (Nat.succ_le_succ l)⟩
      rintro ⟨h,b⟩ (_|j) l
      · exact h
      rw [Function.iterate_succ_apply]
      exact b _ (Nat.le_of_succ_le_succ l)
    rw [a,ih]
    by_cases h : f = 0
    · simp [h,IsRoot]
    by_cases z : f.IsRoot 1
    · have d : derivative f ≠ 0 := by
        intro bad
        have t := eq_C_of_derivative_eq_zero bad
        have a' : f.eval 1 = 0 := z
        rw [t,eval_C] at a'
        exact h (by rw [t,a',map_zero])
      have ef : euler f ≠ 0 := mul_ne_zero X_ne_zero d
      have drop : (euler f).rootMultiplicity 1 = f.rootMultiplicity 1 - 1 := by
        change (X * derivative f).rootMultiplicity 1 = _
        rw [rootMultiplicity_mul ef,derivative_rootMultiplicity_of_root z,
          rootMultiplicity_eq_zero_iff.mpr (by simp [IsRoot]),zero_add]
      simp only [drop,h,ef,z,true_and,false_or]
      omega
    have eq : f.rootMultiplicity 1 = 0 := rootMultiplicity_eq_zero_iff.mpr fun b => (z b).elim
    simp only [z,h,eq,false_and,false_or,Nat.not_lt_zero]

assert_kernel_only zero_test

end Law

end
end TetraStereo.Four
