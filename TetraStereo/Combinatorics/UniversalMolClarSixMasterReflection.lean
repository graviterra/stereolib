import TetraStereo.Combinatorics.UniversalMolClarSixMasterSeed

/-! # Counting a triple zero when the tangent lies on the imaginary axis
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {P Q : ℂ[X]} {D : Finset ℂ} {k n : ℕ}

def skew (P Q : ℂ[X]) := P * Frame.turn Q - Q * Frame.turn P

theorem skew_degree (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n) :
    (skew P Q).natDegree ≤ 2*n := by
  apply (natDegree_sub_le _ _).trans
  rw [two_mul]
  refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  · rw [turn_degree]
    exact Nat.add_le_add p q
  rw [turn_degree]
  exact Nat.add_le_add q p

theorem simple_zero (P Q : ℂ[X]) : X^1 ∣ skew P Q := by
  rw [X_pow_dvd_iff]
  intro d h
  rw [show d = 0 from by omega,coeff_zero_eq_eval_zero,skew,evaluate,neg_zero]
  simp [secant,mul_comm]

theorem skew_coeff (P Q : ℂ[X]) (j : ℕ) :
    (P * Frame.turn Q).coeff j = ∑ i ∈ range j.succ,
      P.coeff i * ((-1 : ℂ)^(j-i) * Q.coeff (j-i)) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i l => P.coeff i * (Frame.turn Q).coeff l)]
  simp only [turn_coeff]

theorem triple_zero (h : minor P Q 0 1 = 0) : X^3 ∣ skew P Q := by
  rw [X_pow_dvd_iff]
  intro d u
  unfold minor at h
  interval_cases d <;> norm_num [skew,coeff_sub,skew_coeff,turn_coeff,sum_range_succ]
  · ring
  · linear_combination -2*h
  ring

theorem kill (a : Above D) (p : P.natDegree ≤ n)
    (d : X^k ∣ P) (h : n < 2*D.card+k) (z : ∀ x ∈ doubled D, P.eval x = 0) : P = 0 := by
  obtain ⟨V,rfl⟩ := d
  by_cases l : V = 0
  · rw [l,mul_zero]
  rw [natDegree_X_pow_mul _ l] at p
  have w : V.natDegree < (doubled D).card := by rw [a.card];omega
  have t : V = 0 := by
    apply zero_polynomial w
    intro x u
    have b := z x u
    rw [eval_mul,eval_X_pow] at b
    exact (mul_eq_zero.mp b).resolve_left
      (pow_ne_zero _ (show x ≠ 0 from fun e => a.zero (e ▸ u)))
  exact (l t).elim

assert_kernel_only triple_zero
assert_kernel_only kill
end
end TetraStereo.Clar.Six.Master
