import TetraStereo.Combinatorics.UniversalMolClarSixCurveSegre

/-! # Two highest coefficients cancel under opposite translations
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Polynomial
variable {P Q : ℂ[X]} {n : ℕ}

def changeAt (a : ℂ) (P : ℂ[X]) := Polynomial.taylor a P - P

def dropAt (a : ℂ) (P Q : ℂ[X]) :=
  Polynomial.taylor a P * Polynomial.taylor (-a) Q - P*Q

theorem shift_degree (a : ℂ) (h : P.natDegree ≤ n+1) : (changeAt a P).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k m
  rw [changeAt,coeff_sub]
  by_cases e : k = P.natDegree
  · rw [e,coeff_taylor_natDegree,leadingCoeff,sub_self]
  have y : P.natDegree < k := by omega
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact y),
    coeff_eq_zero_of_natDegree_lt y,sub_self]

theorem drop_step (a u v : ℂ) (P Q : ℂ[X]) :
    dropAt a (X*P + C u) (X*Q + C v) =
      (X^2 * dropAt a P Q - C (a^2) * (Polynomial.taylor a P * Polynomial.taylor (-a) Q)) +
      C v * changeAt a (X*P + C u) + C u * changeAt (-a) (X*Q + C v) := by
  simp only [dropAt,changeAt,map_add,taylor_mul,taylor_X,taylor_C,map_neg,map_pow]
  ring

theorem drop_eq (a : ℂ) (P Q : ℂ[X]) :
    dropAt a P Q =
      (X^2 * dropAt a P.divX Q.divX -
        C (a^2) * (Polynomial.taylor a P.divX * Polynomial.taylor (-a) Q.divX)) +
      C (Q.coeff 0) * changeAt a P + C (P.coeff 0) * changeAt (-a) Q := by
  simpa only [X_mul_divX_add] using drop_step a (P.coeff 0) (Q.coeff 0) P.divX Q.divX

theorem drop_constant (a : ℂ) (p : P.natDegree ≤ 0) (q : Q.natDegree ≤ 0) :
    dropAt a P Q = 0 := by
  rw [dropAt,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero p),
    eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero q),taylor_C,taylor_C,sub_self]

theorem drop_degree (a : ℂ) (p : P.natDegree ≤ n+1) (q : Q.natDegree ≤ n+1) :
    (dropAt a P Q).natDegree ≤ 2*n := by
  induction n using Nat.strong_induction_on generalizing P Q with
  | h n ih =>
    have u : P.divX.natDegree ≤ n := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have v : Q.divX.natDegree ≤ n := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have b : (X^2 * dropAt a P.divX Q.divX).natDegree ≤ 2*n := by
      cases n with
      | zero => simp [drop_constant a u v]
      | succ n =>
        have t := ih n (Nat.lt_succ_self _) u v
        refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        omega
    rw [drop_eq]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_sub_le _ _).trans (max_le b ?_)
        refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        rw [natDegree_taylor,natDegree_taylor]
        omega
      exact (natDegree_C_mul_le _ _).trans ((shift_degree _ p).trans (by omega))
    exact (natDegree_C_mul_le _ _).trans ((shift_degree _ q).trans (by omega))

assert_kernel_only drop_degree
end
end TetraStereo.Clar.Six.Curve
