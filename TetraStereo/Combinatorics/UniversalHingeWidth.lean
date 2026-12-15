import TetraStereo.Combinatorics.UniversalHingeWidthPole

/-! # Width obstruction for three separated sites in a spherical shell

For a zero-sum affine combination of the three sites, its norm controls
the sum of absolute coefficients. The estimate is useful as soon as
the squared separation exceeds the shell's squared-distance spread.
The division-free statement also covers degenerate data. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

theorem triangle_width (p : Fin 3 → V) (q : V) (l u c R : ℝ)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (cap : u ≤ R^2)
    (dist : ∀ i, ‖p i-q‖^2 ∈ Set.Icc l u) (sep : ∀ i j, i ≠ j → c ≤ ‖p i-p j‖)
    (a : Fin 3 → ℝ) (zero : ∑ i, a i = 0) :
    (c^2-(u-l)) * (∑ i, |a i|) ≤ 4*R*‖∑ i, a i • p i‖ := by
  by_cases ne : a = 0
  · simp [ne]
  obtain ⟨i,m,w,_,_,_,_,ab,_,eq,pole⟩ := triangle_pole p a zero ne
  have size : ‖q-p i‖ ≤ R := by
    rw [norm_sub_rev]
    exact (sq_le_sq₀ (norm_nonneg _) hR).mp ((dist i).2.trans cap)
  let z := (∑ j, w j • p j)-p i
  have dot := (real_inner_le_norm (q-p i) z).trans
    (mul_le_mul_of_nonneg_right size (norm_nonneg z))
  have gap : c^2-(u-l) ≤ 2 * (R * ‖z‖) :=
    (pole q l u c hc dist sep).trans (mul_le_mul_of_nonneg_left dot (by norm_num))
  rw [ab,eq,norm_smul,Real.norm_eq_abs,norm_sub_rev (p i)]
  change (c^2-(u-l)) * (2*|m|) ≤ 4*R*(|m| * ‖z‖)
  linarith only [mul_le_mul_of_nonneg_right gap (abs_nonneg m)]

assert_kernel_only triangle_width
end
end TetraStereo.Combinatorics.Universal.Hinge
