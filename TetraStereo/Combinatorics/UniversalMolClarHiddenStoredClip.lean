import TetraStereo.Combinatorics.UniversalMolClarHiddenStoredTransition

/-! # A clipped Hellinger potential controls one-sided expected cost -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Stored

variable {p q r t δ : ℝ} {n d : ℕ}

def penalty (p q r t : ℝ) := p+t^2*q-2*t*r

theorem geom_sq (hp : 0 ≤ p) (hq : 0 ≤ q) : geom p q ^ 2 = p*q := by
  rw [geom,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq]

theorem clipped (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (le : r ≤ geom p q)
    (ht : 0 ≤ t) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ t ∧ u*r ≤ p ∧ penalty p q r u ≤ penalty p q r t := by
  by_cases e : t*r ≤ p
  · exact ⟨t,ht,le_rfl,e,le_rfl⟩
  have rp : 0 < r := lt_of_le_of_ne hr (by rintro e'; subst r; simp [hp] at e)
  let u := p/r
  have a : u ≤ t := (div_le_iff₀ rp).mpr (le_of_not_ge e)
  have b : u*r = p := div_mul_cancel₀ _ rp.ne'
  have c : r ≤ u*q := by
    apply (mul_le_mul_iff_left₀ rp).mp
    rw [mul_right_comm u q,b,←sq]
    exact (pow_le_pow_left₀ hr le 2).trans_eq (geom_sq hp hq)
  have m : 0 ≤ (t+u)*q-2*r := by linarith only [c,mul_le_mul_of_nonneg_right a hq]
  refine ⟨u,div_nonneg hp rp.le,a,b.le,?_⟩
  unfold penalty
  linarith only [mul_nonneg (sub_nonneg.mpr a) m]

theorem penalty_nonnegative (hp : 0 ≤ p) (hq : 0 ≤ q) (le : r ≤ geom p q) (ht : 0 ≤ t) :
    deficit p (t^2*q) ≤ penalty p q r t := by
  apply (deficit_le _ _).trans
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht,sub_sq,mul_pow,Real.sq_sqrt hp,
    Real.sq_sqrt hq]
  unfold penalty
  unfold geom at le
  linarith only [mul_le_mul_of_nonneg_left le ht]

theorem activation (u : δ ≤ 1) (hr : 0 ≤ r) {w : ℝ}
    (step : (1-δ)^d * r ≤ w) : r ≤ w + δ*(d:ℝ)*r := by
  have b := one_add_mul_le_pow (show -2 ≤ -δ by linarith) d
  simp only [←sub_eq_add_neg] at b
  linarith only [step,mul_le_mul_of_nonneg_right b hr]

assert_kernel_only clipped
assert_kernel_only penalty_nonnegative
assert_kernel_only activation

end Stored

end
end TetraStereo.Clar.Hidden
