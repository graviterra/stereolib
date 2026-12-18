import TetraStereo.Combinatorics.UniversalMolClarLoopStarParseval

/-! # Counting the words that carry the phase

The active Pauli words divide equally between the real and imaginary
coordinates. Their exact count is determined by the two dimer overlaps.
No enumeration of the exponentially many Pauli words is involved.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q R : Perm I}

theorem Coincident.orthogonal (h : Coincident P Q R) :
    form (Bonds.bond P) (residual Q R) eye = 0 := by
  simp only [form,residual,mul_sub,sub_mul,sum_sub_distrib]
  change form (Bonds.bond P) (Bonds.bond Q) eye - form (Bonds.bond P) (Bonds.bond R) eye = 0
  rw [overlap_form,overlap_form,h.overlap_eq,sub_self]

theorem residual_norm (Q R : Perm I) :
    form (residual Q R) (residual Q R) eye = 2 * (1 - (overlap Q R : ℂ)) := by
  simp only [form,residual,map_sub,mul_sub,sub_mul,sum_sub_distrib]
  change (form (Bonds.bond Q) (Bonds.bond Q) eye - form (Bonds.bond R) (Bonds.bond Q) eye) -
    (form (Bonds.bond Q) (Bonds.bond R) eye - form (Bonds.bond R) (Bonds.bond R) eye) = _
  rw [bond_norm,bond_norm,overlap_form,overlap_form,overlap_swap R Q]
  ring

theorem Coincident.square_sum (h : Coincident P Q R) :
    ∑ w, cross P Q R w * cross P Q R w = 0 := by
  unfold cross
  rw [parseval,h.orthogonal,mul_zero]

theorem modulus_sum (P Q R : Perm I) :
    (∑ w, cross P Q R w * conj (cross P Q R w)) =
      (2:ℂ)^Fintype.card (Sites I) * 2 * (1 - (overlap Q R : ℂ)) := by
  unfold cross
  simp only [← Circle.form_reverse]
  rw [parseval,bond_norm,residual_norm,mul_one,mul_assoc]

def sector (w : Quantum.Word (Sites I)) := decide (Even (occurs Y w))
def countActive (P Q R : Perm I) (b : Bool) :=
  (univ.filter fun w => Active P Q R w ∧ sector w = b).card

def parity (b : Bool) : ℂ := if b then 1 else -1

theorem parity_conj (P Q R : Perm I) (w : Quantum.Word (Sites I)) :
    conj (cross P Q R w) = parity (sector w) * cross P Q R w := by
  rw [cross_conj,parity,sector]
  rcases Nat.even_or_odd (occurs Y w) with e|e
  · rw [decide_eq_true e,if_pos rfl,e.neg_one_pow]
  rw [decide_eq_false (Nat.not_even_iff_odd.mpr e),if_neg Bool.false_ne_true,e.neg_one_pow]

theorem signed_square (P Q R : Perm I) (w : Quantum.Word (Sites I)) :
    cross P Q R w * cross P Q R w =
      parity (sector w) * (cross P Q R w * conj (cross P Q R w)) := by
  rw [parity_conj]
  cases sector w <;> simp [parity]

theorem Coincident.count_term (h : Coincident P Q R) (b : Bool) (w : Quantum.Word (Sites I)) :
    (if Active P Q R w ∧ sector w = b then 8 * (overlap P Q : ℂ)^2 else 0) =
      cross P Q R w * conj (cross P Q R w) + parity b * (cross P Q R w * cross P Q R w) := by
  by_cases a : Active P Q R w
  · have e : cross P Q R w * conj (cross P Q R w) = (2 * (overlap P Q : ℂ))^2 := by
      rw [mul_comm,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,h.active a,
        Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [signed_square,e]
    cases sector w <;> cases b <;> simp [a,parity] <;> ring
  simp [a,h.inactive a]

theorem Coincident.count_equation (h : Coincident P Q R) (b : Bool) :
    (countActive P Q R b : ℝ) * (4 * (overlap P Q)^2) =
      (2:ℝ)^Fintype.card (Sites I) * (1 - overlap Q R) := by
  have e := sum_congr (s₁ := univ) rfl fun w _ => h.count_term b w
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,h.square_sum,
    mul_zero,add_zero,modulus_sum] at e
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat,countActive]
  linear_combination e / 2

theorem Coincident.count_formula (h : Coincident P Q R) (b : Bool) :
    (countActive P Q R b : ℝ) =
      (2:ℝ)^Fintype.card (Sites I) * (1 - overlap Q R) / (4 * (overlap P Q)^2) := by
  have o := overlap_pos P Q
  exact (eq_div_iff (by positivity)).mpr (h.count_equation b)

theorem Coincident.balanced (h : Coincident P Q R) :
    countActive P Q R true = countActive P Q R false := by
  have e := (h.count_formula true).trans (h.count_formula false).symm
  exact_mod_cast e

assert_kernel_only modulus_sum
assert_kernel_only Coincident.count_formula
assert_kernel_only Coincident.balanced
end
end TetraStereo.Clar.Star
