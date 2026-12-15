import TetraStereo.Combinatorics.UniversalFlipRadiusSpoke
import TetraStereo.Combinatorics.UniversalFlipPolygonBand

/-!
# A greatest admissible vector preserving every shorter arc

Replace each upper bound by the minimum of itself and the sum of all
other bounds. On either side of any bipartition, either no entry changed
or a single changed entry already accounts for the entire opposite
side. The smaller sum therefore stays fixed. The singleton partitions
give all polygon inequalities, and the arc partitions retain every
radius at once. All lengths here are ordinary lengths.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open Finset

variable {J : Type} [Fintype J]

noncomputable def shorten (h : J → ℝ) (i : J) : ℝ :=
  min (h i) ((∑ j, h j) - h i)

private theorem complement_sum [DecidableEq J] (h : J → ℝ) (U : Finset J) :
    (∑ j, h j) - ∑ j ∈ U, h j = ∑ j ∈ Uᶜ, h j := by
  rw [← sum_add_sum_compl U h,add_sub_cancel_left]

theorem shorten_nonneg (h : J → ℝ) (nn : ∀ i, 0 ≤ h i) (i : J) : 0 ≤ shorten h i :=
  le_min (nn i) (sub_nonneg.mpr (single_le_sum (f := h) (fun j _ => nn j) (mem_univ i)))

private theorem side_lower [DecidableEq J] (h : J → ℝ) (nn : ∀ i, 0 ≤ h i)
    (U : Finset J) :
    min (∑ j ∈ U, h j) (∑ j ∈ Uᶜ, h j) ≤ ∑ j ∈ U, shorten h j := by
  by_cases unchanged : ∀ i ∈ U, shorten h i = h i
  · rw [sum_congr rfl unchanged]
    exact min_le_left _ _
  push Not at unchanged
  obtain ⟨i,hi,diff⟩ := unchanged
  have lt : (∑ j, h j) - h i < h i :=
    lt_of_not_ge fun le => diff (min_eq_left le)
  have eq : shorten h i = (∑ j, h j) - h i := min_eq_right lt.le
  have one := single_le_sum (f := h) (fun j _ => nn j) hi
  apply (min_le_right _ _).trans
  apply le_trans _ (single_le_sum (f := shorten h) (fun j _ => shorten_nonneg h nn j) hi)
  rw [eq,← complement_sum h U]
  exact sub_le_sub_left one _

/-- All bipartition minima are preserved, with no prescribed cyclic order. -/
theorem shorten_partition (h : J → ℝ) (nn : ∀ i, 0 ≤ h i) (U : Finset J) :
    min (∑ j ∈ U, shorten h j) ((∑ j, shorten h j) - ∑ j ∈ U, shorten h j) =
      min (∑ j ∈ U, h j) ((∑ j, h j) - ∑ j ∈ U, h j) := by
  classical
  rw [complement_sum _ U,complement_sum _ U]
  have upper (W : Finset J) : ∑ j ∈ W, shorten h j ≤ ∑ j ∈ W, h j :=
    sum_le_sum fun i _ => min_le_left _ _
  refine le_antisymm (min_le_min (upper U) (upper Uᶜ))
    (le_min (side_lower h nn U) ?_)
  rw [min_comm]
  simpa only [compl_compl] using side_lower h nn Uᶜ

theorem shorten_polygon (h : J → ℝ) (nn : ∀ i, 0 ≤ h i) (i : J) :
    2 * shorten h i ≤ ∑ j, shorten h j := by
  classical
  have eq := shorten_partition h nn {i}
  simp only [sum_singleton] at eq
  change min _ _ = shorten h i at eq
  have le := eq.symm.trans_le (min_le_right _ _)
  linarith only [le]

/-- This is the greatest polygon-feasible vector under the upper bounds. -/
theorem shorten_greatest {r h : J → ℝ} (le : ∀ i, r i ≤ h i)
    (ok : ∀ i, 2*r i ≤ ∑ j, r j) (i : J) : r i ≤ shorten h i := by
  classical
  have sub : (∑ j, r j) - r i ≤ (∑ j, h j) - h i := by
    have c (f : J → ℝ) : (∑ j, f j) - f i = ∑ j ∈ ({i} : Finset J)ᶜ, f j := by
      simpa only [sum_singleton] using complement_sum f {i}
    rw [c r,c h]
    exact sum_le_sum (fun j _ => le j)
  exact le_min (le i) (by linarith only [ok i,sub])

variable {n : ℕ}

theorem shorten_radius (h : Fin (n+3) → ℝ) (nn : ∀ i, 0 ≤ h i) (k : ℕ) :
    radius (shorten h) k = radius h k :=
  shorten_partition h nn (univ.filter (fun j : Fin (n+3) => j.val < k))

theorem trim (l h : Fin (n+3) → ℝ) (pos : ∀ i, 0 < l i) (ord : ∀ i, l i ≤ h i)
    (ok : ∀ i, l i + h i ≤ ∑ j, h j) :
    ∃ r, Admissible r ∧ (∀ i, r i ∈ Set.Icc (l i) (h i)) ∧ ∀ k, radius r k = radius h k := by
  have nn (i) := (pos i).le.trans (ord i)
  have b (i) : shorten h i ∈ Set.Icc (l i) (h i) :=
    ⟨le_min (ord i) (le_sub_iff_add_le.mpr (ok i)),min_le_left _ _⟩
  exact ⟨shorten h,fun i => ⟨(pos i).trans_le (b i).1,shorten_polygon h nn i⟩,
    b,shorten_radius h nn⟩

assert_kernel_only shorten_partition
assert_kernel_only shorten_polygon
assert_kernel_only shorten_greatest
assert_kernel_only shorten_radius
assert_kernel_only trim

end TetraStereo.Combinatorics.Universal.Flip.Cone
