import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# An open hemisphere of pairwise nonacute directions

Taking absolute values of coefficients cannot increase the squared norm of
a linear combination. Its projection along the hemisphere axis therefore
bounds a weighted sum of the absolute coefficients. Strict positivity on
each direction gives independence, hence at most three directions in space.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

section
variable {I : Type} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v : I → E} {d : E}

theorem nonacute_abs_sum (k : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ ≤ 0)
    (s : Finset I) (w : I → ℝ) :
    ‖∑ i ∈ s, |w i| • v i‖ ≤ ‖∑ i ∈ s, w i • v i‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [← real_inner_self_eq_norm_sq,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · subst j
    rw [← sq,← sq,sq_abs]
  rw [← abs_mul]
  exact mul_le_mul_of_nonpos_right (le_abs_self _) (k j i (Ne.symm h))

theorem hemisphere_bound (k : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ ≤ 0)
    (d : E) (s : Finset I) (w : I → ℝ) :
    ∑ i ∈ s, |w i| * ⟪d,v i⟫_ℝ ≤ ‖d‖ * ‖∑ i ∈ s, w i • v i‖ := by
  calc
    _ = ⟪d,∑ i ∈ s, |w i| • v i⟫_ℝ := by simp only [inner_sum,real_inner_smul_right]
    _ ≤ ‖d‖ * ‖∑ i ∈ s, |w i| • v i‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (nonacute_abs_sum k s w) (norm_nonneg _)

theorem hemisphere_independent (h : ∀ i, 0 < ⟪d,v i⟫_ℝ)
    (k : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ ≤ 0) : LinearIndependent ℝ v := by
  apply linearIndependent_iff'.mpr
  intro s w zero i hi
  by_contra ne
  have pos : 0 < ∑ j ∈ s, |w j| * ⟪d,v j⟫_ℝ :=
    Finset.sum_pos' (fun j _ => mul_nonneg (abs_nonneg _) (h j).le)
      ⟨i,hi,mul_pos (abs_pos.mpr ne) (h i)⟩
  have bound := hemisphere_bound k d s w
  rw [zero,norm_zero,mul_zero] at bound
  exact (not_lt_of_ge bound) pos

end

theorem hemisphere {I : Type} {v : I → V} {d : V}
    (h : ∀ i, 0 < ⟪d,v i⟫_ℝ) (k : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ ≤ 0) :
    LinearIndependent ℝ v :=
  hemisphere_independent h k

theorem hemisphere_card {I : Type} [Fintype I] {v : I → V} {d : V}
    (h : ∀ i, 0 < ⟪d,v i⟫_ℝ) (k : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ ≤ 0) :
    Fintype.card I ≤ 3 := by
  simpa [V,finrank_euclideanSpace] using (hemisphere h k).fintype_card_le_finrank

assert_kernel_only nonacute_abs_sum
assert_kernel_only hemisphere_bound
assert_kernel_only hemisphere_independent
assert_kernel_only hemisphere
assert_kernel_only hemisphere_card
end TetraStereo.Combinatorics.Universal.Packing
