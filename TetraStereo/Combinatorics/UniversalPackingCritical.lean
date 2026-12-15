import TetraStereo.Combinatorics.HexagonOrbitFrame

/-!
# Isolating the width of the extremal contact pattern

The parameter w is the full width of the interval of squared spans.
The angular tolerance δ in the unit-bond model is w / 4. This file
identifies the unique admissible root of the contact polynomial.
No assumption is made that every optimal configuration has these contacts.
-/
namespace TetraStereo.Combinatorics.Universal.Packing.Critical
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def quartic (w : ℝ) := 81*w^4 - 4751*w^2 + 276
def width : ℝ := Real.sqrt ((4751 - 13 * Real.sqrt 133033) / 162)
def delta : ℝ := width/4

theorem width_basis : width^2 = (4751 - 13 * Real.sqrt 133033) / 162 := by
  apply Real.sq_sqrt
  have b : Real.sqrt 133033 ≤ 365 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 133033)]
    norm_num
  linarith

theorem width_range : width ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _,le_of_sq_le_sq ?_ (by norm_num)⟩
  have b : 360 ≤ Real.sqrt 133033 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 133033)]
    norm_num
  linarith only [width_basis,b]

theorem width_root : quartic width = 0 := by
  rw [quartic,show width^4 = (width^2)^2 by ring,width_basis]
  linear_combination (169/324) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 133033)

theorem quartic_decreasing : StrictAntiOn quartic (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy h
  have xy : x^2 < y^2 := by nlinarith [hx.1]
  have neg : 81*(x^2+y^2) - 4751 < 0 := by nlinarith [hx.1,hy.1,hx.2,hy.2]
  unfold quartic
  linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr xy) neg]

theorem root_iff {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) : quartic w = 0 ↔ w = width :=
  ⟨fun h => quartic_decreasing.injOn hw width_range (h.trans width_root.symm),
    fun h => h.symm ▸ width_root⟩

theorem delta_interval :
    0.06028613253581261641452568155 < delta ∧ delta < 0.06028613253581261641452568156 := by
  have lt (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (h : 0 < quartic x) : x < width := by
    by_contra! e
    exact (width_root.trans_lt h).not_ge (quartic_decreasing.antitoneOn width_range hx e)
  have gt (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (h : quartic x < 0) : width < x := by
    by_contra! e
    exact (h.trans_eq width_root.symm).not_ge (quartic_decreasing.antitoneOn hx width_range e)
  unfold delta
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    apply lt <;> norm_num [quartic,Set.mem_Icc]
  rw [div_lt_iff₀ (by norm_num)]
  apply gt <;> norm_num [quartic,Set.mem_Icc]

assert_kernel_only width_basis
assert_kernel_only width_range
assert_kernel_only width_root
assert_kernel_only quartic_decreasing
assert_kernel_only root_iff
assert_kernel_only delta_interval
end
end TetraStereo.Combinatorics.Universal.Packing.Critical
