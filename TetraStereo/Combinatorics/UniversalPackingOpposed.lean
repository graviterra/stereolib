import TetraStereo.Combinatorics.UniversalHingeOpposite

/-!
# Opposite convex displacements bound the depth of a common site

Measure a point M from both sides of a biclique. After averaging the
far-side inequalities, the weights that cancel M give the harmonic
mean of two heights. The remaining quadratic has maximum D²/8.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Hinge Hinge.Gap

private theorem harmonic {a b D K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a+b)*(K+2*a*b) ≤ 2*b*(D*a)) : K ≤ D^2/8 := by
  have hp := add_pos ha hb
  let t := (2*a*b)/(a+b)
  have ht : t*(a+b) = 2*a*b := div_mul_cancel₀ _ hp.ne'
  have he : t^2 ≤ a*b := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    rw [← mul_pow,ht]
    linarith only [mul_nonneg (mul_pos ha hb).le (sq_nonneg (a-b))]
  have f : K+2*a*b ≤ D*t := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_comm (a+b) (D*t),mul_assoc D,ht]
    linarith only [h]
  linarith only [he,f,sq_nonneg (D-4*t)]

theorem opposed_bound {A B X Y M : V} {K : ℝ}
    (x : 0 < ⟪Y-X,A⟫_ℝ) (y : 0 < ⟪X-Y,B⟫_ℝ)
    (opp : ⟪B,A⟫_ℝ = -(‖A‖*‖B‖))
    (p : K ≤ 2*⟪Y-M+B,A⟫_ℝ) (q : K ≤ 2*⟪X-M+A,B⟫_ℝ) :
    K ≤ ‖Y-X‖^2 / 8 := by
  have ha : 0 < ‖A‖ := norm_pos_iff.mpr (fun h => by simp [h] at x)
  have hb : 0 < ‖B‖ := norm_pos_iff.mpr (fun h => by simp [h] at y)
  have cancel : ‖A‖ • B + ‖B‖ • A = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_norm]
    rw [real_inner_comm B A,opp]
    ring
  have h : ‖A‖ * ⟪X-M,B⟫_ℝ + ‖B‖ * ⟪X-M,A⟫_ℝ = 0 := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,cancel,inner_zero_right]
  rw [inner_add_left,opp,show Y-M = (Y-X)+(X-M) by abel,inner_add_left] at p
  rw [inner_add_left,real_inner_comm B A,opp] at q
  apply harmonic ha hb
  linarith only [h,mul_le_mul_of_nonneg_left p hb.le,mul_le_mul_of_nonneg_left q ha.le,
    mul_le_mul_of_nonneg_left (real_inner_le_norm (Y-X) A) hb.le]

assert_kernel_only opposed_bound
end
end TetraStereo.Combinatorics.Universal.Packing
