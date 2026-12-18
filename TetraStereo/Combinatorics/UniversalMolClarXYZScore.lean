import TetraStereo.Combinatorics.UniversalMolClarXYZDual

/-! # A bounded complex score on each individual outcome -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {K : ℝ}

def spot (z : Bits I) : Bits I → ℂ := Pi.single z 1
def score (g : (Bits I → ℂ) →ₗ[ℝ] ℝ) (z : Bits I) : ℂ :=
  (g (spot z) : ℂ) - Complex.I * (g (Complex.I • spot z) : ℂ)

theorem score_real (g : (Bits I → ℂ) →ₗ[ℝ] ℝ) (z : Bits I) (t : ℂ) :
    (score g z * t).re = g (t • spot z) := by
  have m : t • spot z = t.re • spot z + t.im • (Complex.I • spot z) := by
    rw [←Complex.coe_smul,←Complex.coe_smul,←mul_smul,←add_smul,Complex.re_add_im]
  rw [m,map_add,map_smul,map_smul]
  simp [score]
  ring

theorem score_bound (g : (Bits I → ℂ) →ₗ[ℝ] ℝ) (h : ∀ y, |g y| ≤ K * mass y)
    (z : Bits I) : ‖score g z‖ ≤ K := by
  have m : mass (conj (score g z) • spot z) = ‖score g z‖ := by
    simp [mass,spot,Pi.single_apply,mul_ite,apply_ite norm]
  have t := h (conj (score g z) • spot z)
  rw [m,←score_real,Complex.mul_conj,Complex.ofReal_re,←Complex.sq_norm,abs_of_nonneg
    (sq_nonneg _),sq] at t
  by_cases e : score g z = 0
  · have p := (abs_nonneg _).trans (h (spot z))
    simpa [e,mass,spot,Pi.single_apply,apply_ite norm] using p
  exact le_of_mul_le_mul_right t (norm_pos_iff.mpr e)

theorem score_sum (g : (Bits I → ℂ) →ₗ[ℝ] ℝ) (y : Bits I → ℂ) :
    (∑ z, score g z * y z).re = g y := by
  have e (z : Bits I) : y z • spot z = Pi.single z (y z) := by
    funext t
    simp [spot,Pi.single_apply,mul_ite]
  rw [Complex.re_sum]
  simp only [score_real,e,←map_sum,univ_sum_single]

assert_kernel_only score_bound
assert_kernel_only score_sum
end
end TetraStereo.Clar.XYZ
