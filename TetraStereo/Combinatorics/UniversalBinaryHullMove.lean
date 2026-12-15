import TetraStereo.Combinatorics.UniversalBinaryHullGap

/-!
# Cost in displacement of making two weighted ray sums coincide

A translation of the center enters once with the signed difference of
the two masses. For masses U ≥ V, the three error coefficients U, V,
and U−V add up to exactly 2U.
-/
namespace TetraStereo.Combinatorics.Universal.Binary.Hull
open HexagonStrip Packing
noncomputable section

variable {I : Type} [Fintype I] {p q : I → V} {r : ℝ} {i : I} {u v : I → ℝ}

private theorem position_error (move : ∀ j, ‖q j - p j‖ ≤ r) (nn : ∀ j, 0 ≤ u j) :
    ‖∑ j, u j • (p j-q j)‖ ≤ (∑ j, u j) * r := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (nn j), norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (move j) (nn j)

private theorem rays_error (p q : I → V) (i : I) (u : I → ℝ) :
    rays p i u - rays q i u =
      (∑ j, u j • (p j-q j)) - (∑ j, u j) • (p i-q i) := by
  simp only [rays, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  abel

theorem collapse_bound (move : ∀ j, ‖q j - p j‖ ≤ r)
    (a : ∀ j, 0 ≤ u j) (b : ∀ j, 0 ≤ v j)
    (mass : (∑ j, v j) ≤ ∑ j, u j) (same : rays q i u = rays q i v) :
    ‖rays p i u - rays p i v‖ ≤ (∑ j, u j) * (2*r) := by
  have balance : rays p i u - rays p i v =
      ((∑ j, u j • (p j-q j)) - (∑ j, v j • (p j-q j))) -
        ((∑ j, u j) - (∑ j, v j)) • (p i-q i) := by
    calc
      _ = (rays p i u - rays q i u) - (rays p i v - rays q i v) := by rw [same]; abel
      _ = _ := by rw [rays_error, rays_error, sub_smul]; abel
  rw [balance]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr mass), norm_sub_rev (p i)]
  have arms := (norm_sub_le _ _).trans
    (add_le_add (position_error move a) (position_error move b))
  apply (add_le_add arms (mul_le_mul_of_nonneg_left (move i) (sub_nonneg.mpr mass))).trans
  exact le_of_eq (by ring)

theorem separate {G : Net I} (h : Spare G p r) (o : G.Obtuse p)
    (move : ∀ j, ‖q j - p j‖ ≤ r) (a : Weights G i u) (b : Weights G i v)
    (sep : ∀ j, v j ≠ 0 → u j = 0) : rays q i u ≠ rays q i v := by
  intro same
  rcases le_total (∑ j, v j) (∑ j, u j) with le | le
  · exact (a.gap b h o sep).not_ge (collapse_bound move a.nonneg b.nonneg le same)
  have rev : ∀ j, u j ≠ 0 → v j = 0 := fun j u' => by_contra fun v' => u' (sep j v')
  exact (b.gap a h o rev).not_ge (collapse_bound move b.nonneg a.nonneg le same.symm)

assert_kernel_only collapse_bound
assert_kernel_only separate
end
end TetraStereo.Combinatorics.Universal.Binary.Hull
