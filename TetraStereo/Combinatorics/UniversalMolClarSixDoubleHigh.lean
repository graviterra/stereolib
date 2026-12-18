import TetraStereo.Combinatorics.UniversalMolClarSixDoublePair

/-! # How the tangent at infinity reduces the degree of the reflection determinant
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {n : ℕ} {P Q : ℂ[X]}

theorem at_top (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n) :
    (P * Frame.turn Q).coeff (2*n) = P.coeff n * ((-1 : ℂ)^n * Q.coeff n) := by
  rw [skew_coeff,sum_eq_single n]
  · rw [show 2*n-n = n by omega]
  · intro i _ h
    by_cases t : n < i
    · rw [coeff_eq_zero_of_natDegree_lt (p.trans_lt t),zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < 2*n-i by omega),mul_zero,mul_zero]
  exact fun h => (h (mem_range.mpr (by omega))).elim

theorem penultimate (u : 0 < n) (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n) :
    (P * Frame.turn Q).coeff (2*n-1) =
      P.coeff (n-1)*((-1 : ℂ)^n * Q.coeff n) +
      P.coeff n*((-1 : ℂ)^(n-1) * Q.coeff (n-1)) := by
  have v : ({n-1,n} : Finset ℕ) ⊆ range (2*n-1).succ := by
    intro i h
    simp only [mem_insert,mem_singleton] at h
    rw [mem_range];omega
  rw [skew_coeff,←sum_subset v]
  · rw [sum_insert (by simp;omega),sum_singleton,show 2*n-1-(n-1) = n by omega,
      show 2*n-1-n = n-1 by omega]
  intro i _ h
  simp only [mem_insert,mem_singleton] at h
  by_cases t : n < i
  · rw [coeff_eq_zero_of_natDegree_lt (p.trans_lt t),zero_mul]
  rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < 2*n-1-i by omega),mul_zero,mul_zero]

theorem high (u : 0 < n) (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n)
    (e : minor P Q n (n-1) = 0) : (Master.skew P Q).natDegree ≤ 2*n-2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  by_cases t : 2*n < j
  · exact coeff_eq_zero_of_natDegree_lt ((skew_degree p q).trans_lt t)
  rcases show j = 2*n ∨ j = 2*n-1 by omega with rfl|rfl
  · rw [Master.skew,coeff_sub,at_top p q,at_top q p]
    ring
  rw [Master.skew,coeff_sub,penultimate u p q,penultimate u q p]
  unfold minor at e
  linear_combination (((-1:ℂ)^(n-1))-((-1:ℂ)^n))*e

assert_kernel_only high
end
end TetraStereo.Clar.Six.Double
