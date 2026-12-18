import TetraStereo.Combinatorics.UniversalMolClarSixFrameFree

/-! # Even polynomials as polynomials in the squared argument
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Bethe
variable {P Q : ℂ[X]}

def turn (P : ℂ[X]) := P.comp (-X)

theorem turn_eval (P : ℂ[X]) (z : ℂ) : (turn P).eval z = P.eval (-z) := by
  rw [turn,eval_comp,eval_neg,eval_X]

theorem turn_degree (P : ℂ[X]) : (turn P).natDegree = P.natDegree := by
  rw [turn,natDegree_comp,natDegree_neg,natDegree_X,mul_one]

theorem turn_mul (P Q : ℂ[X]) : turn (P*Q) = turn P * turn Q := mul_comp _ _ _

theorem turn_live (p : P ≠ 0) : turn P ≠ 0 := by
  intro e
  apply p
  apply Polynomial.funext
  intro z
  have t := turn_eval P (-z)
  rw [e,eval_zero,neg_neg] at t
  rw [eval_zero,t.symm]

theorem turn_coeff (P : ℂ[X]) (i : ℕ) :
    (turn P).coeff i = (-1 : ℂ)^i * P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q p q =>
    rw [turn,add_comp,coeff_add,←turn,←turn,p,q,coeff_add,mul_add]
  | monomial n a =>
    have e : (-X : ℂ[X])^n = C ((-1 : ℂ)^n) * X^n := by
      rw [map_pow,map_neg,map_one,←mul_pow,neg_one_mul]
    rw [turn,monomial_comp,e,mul_left_comm,coeff_C_mul,C_mul_X_pow_eq_monomial,coeff_monomial]
    split
    · rename_i h
      rw [h]
    simp

theorem compressed (p : turn P = P) : Polynomial.expand ℂ 2 (Polynomial.contract 2 P) = P := by
  ext n
  rw [coeff_expand (by decide : 0 < 2),coeff_contract (by decide : 2 ≠ 0)]
  split
  · rename_i h
    rw [Nat.div_mul_cancel h]
  rename_i h
  have o : Odd n := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
  have b := turn_coeff P n
  rw [p,o.neg_one_pow,neg_one_mul] at b
  linear_combination (-1/2 : ℂ) * b

theorem real_contract (p : Reflect P) : Reflect (Polynomial.contract 2 P) := by
  have e : mate (Polynomial.contract 2 P) = Polynomial.contract 2 P := by
    ext n
    rw [mate,coeff_map,coeff_contract (by decide : 2 ≠ 0),reflected_coeff p]
  intro z
  rw [←show (mate (Polynomial.contract 2 P)).eval (conj z) =
    conj ((Polynomial.contract 2 P).eval z) by rw [mate_eval,starRingEnd_self_apply],e]

assert_kernel_only compressed
assert_kernel_only real_contract
end
end TetraStereo.Clar.Six.Frame
