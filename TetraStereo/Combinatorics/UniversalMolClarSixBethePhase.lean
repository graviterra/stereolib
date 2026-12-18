import TetraStereo.Combinatorics.UniversalMolClarSixBetheBalance

/-! # Converting sums of angles into real ratios of products
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Real Complex
variable {J K : Type*} {S : Finset J} {T : Finset K}
  {u : J → ℝ} {v : K → ℝ} {m : ℕ}

theorem phase (x : ℝ) :
    Complex.exp ((angle x : ℂ) * I) =
      (Real.cos (Real.arctan x) : ℂ) * (x + I) := by
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,angle,
    Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub,Real.sin_arctan,Real.cos_arctan]
  push_cast
  ring

def scaleCos (S : Finset J) (u : J → ℝ) := ∏ j ∈ S, Real.cos (Real.arctan (u j))

theorem cos_pos (S : Finset J) (u : J → ℝ) : 0 < scaleCos S u :=
  prod_pos fun _ _ => Real.cos_arctan_pos _

def shifted (S : Finset J) (u : J → ℝ) : ℂ := ∏ j ∈ S, ((u j : ℂ) + I)

theorem exp_phase (S : Finset J) (u : J → ℝ) :
    Complex.exp ((↑(∑ j ∈ S, angle (u j)) : ℂ) * I) =
      (scaleCos S u : ℂ) * shifted S u := by
  rw [Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  simp_rw [phase]
  rw [prod_mul_distrib,shifted,scaleCos,Complex.ofReal_prod]

theorem real_ratio (h : (∑ j ∈ S, angle (u j)) =
    m * π + ∑ j ∈ T, angle (v j)) :
    ∃ c : ℝ, shifted S u = c * shifted T v := by
  have e := exp_phase S u
  rw [h,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,add_mul,
    mul_assoc,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_mul_I,exp_phase] at e
  refine ⟨(-1)^m * scaleCos T v / scaleCos S u,?_⟩
  have w : (scaleCos S u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cos_pos S u).ne'
  push_cast
  rw [div_mul_eq_mul_div,eq_div_iff w]
  linear_combination -e

assert_kernel_only real_ratio
end
end TetraStereo.Clar.Six.Bethe
