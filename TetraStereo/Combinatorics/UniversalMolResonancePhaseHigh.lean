import TetraStereo.Combinatorics.UniversalMolResonancePhaseMatrices

/-!
# Spin two and spin three in closed form

The five spin-two blocks and single spin-three block are scalars.
For nonnegative intertriangle exchange two of the five spin-two
levels are dominated. This leaves three candidates for the crossing
field of the upper two spin sectors.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

private theorem scalar (A : Matrix (Fin 1) (Fin 1) ℝ) (E : ℝ) :
    Mode A E ↔ E = A 0 0 := by
  rw [mode_iff_det, Matrix.det_fin_one]
  simp [sub_eq_zero]
  exact eq_comm

private theorem mode8 (x y z E : ℝ) : Mode (matrices x y z 8) E ↔ E = (y-x)/2 := by
  rw [scalar]
  change E = (x * ((-18 : ℤ) : ℝ) + y * ((18 : ℤ) : ℝ) + z * ((0 : ℤ) : ℝ))/36 ↔ _
  push_cast
  ring_nf

private theorem mode9 (x y z E : ℝ) : Mode (matrices x y z 9) E ↔ E = (x-y)/2 := by
  rw [scalar]
  change E = (x * ((18 : ℤ) : ℝ) + y * ((-18 : ℤ) : ℝ) + z * ((0 : ℤ) : ℝ))/36 ↔ _
  push_cast
  ring_nf

private theorem mode10 (x y z E : ℝ) :
    Mode (matrices x y z 10) E ↔ E = x+y/2-z/2 := by
  rw [scalar]
  change E = (x * ((36 : ℤ) : ℝ) + y * ((18 : ℤ) : ℝ) + z * ((-18 : ℤ) : ℝ))/36 ↔ _
  push_cast
  ring_nf

private theorem mode11 (x y z E : ℝ) :
    Mode (matrices x y z 11) E ↔ E = (y-x)/2+z := by
  rw [scalar]
  change E = (x * ((-18 : ℤ) : ℝ) + y * ((18 : ℤ) : ℝ) + z * ((36 : ℤ) : ℝ))/36 ↔ _
  push_cast
  ring_nf

private theorem mode12 (x y z E : ℝ) :
    Mode (matrices x y z 12) E ↔ E = (x-y)/2+z := by
  rw [scalar]
  change E = (x * ((18 : ℤ) : ℝ) + y * ((-18 : ℤ) : ℝ) + z * ((36 : ℤ) : ℝ))/36 ↔ _
  push_cast
  ring_nf

theorem spin_three (x y z : ℝ) : low x y z 3 = x + y/2 + 3*z/2 := by
  obtain ⟨b,hb,he⟩ := (bottom_isLeast (matrices x y z) 3).1
  have one : ∀ a, spin a = 3 → a = 13 := by decide +kernel
  obtain rfl := one b hb
  rw [scalar] at he
  rw [low, he]
  change (x * ((36 : ℤ) : ℝ) + y * ((18 : ℤ) : ℝ) + z * ((54 : ℤ) : ℝ))/36 = _
  push_cast
  ring

theorem spin_two (x y z : ℝ) (hz : 0 ≤ z) :
    low x y z 2 = min ((x-y)/2) (min ((y-x)/2) (x+y/2-z/2)) := by
  have h := bottom_isLeast (matrices x y z) 2
  unfold low
  apply le_antisymm
  · refine le_min ?_ (le_min ?_ ?_)
    · exact h.2 ⟨9,rfl,(mode9 x y z _).mpr rfl⟩
    · exact h.2 ⟨8,rfl,(mode8 x y z _).mpr rfl⟩
    · exact h.2 ⟨10,rfl,(mode10 x y z _).mpr rfl⟩
  · obtain ⟨b,hb,he⟩ := h.1
    have cases2 : ∀ a, spin a = 2 → a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by
      decide +kernel
    rcases cases2 b hb with rfl|rfl|rfl|rfl|rfl
    · rw [(mode8 x y z _).mp he]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [(mode9 x y z _).mp he]
      exact min_le_left _ _
    · rw [(mode10 x y z _).mp he]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [(mode11 x y z _).mp he]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (le_add_of_nonneg_right hz)
    · rw [(mode12 x y z _).mp he]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right hz)

theorem high_gap (x y z : ℝ) (hz : 0 ≤ z) :
    low x y z 3 - low x y z 2 = max (x/2+y+3*z/2) (max (3*x/2+3*z/2) (2*z)) := by
  have sub_low (a b c : ℝ) : a - min b c = max (a-b) (a-c) := by
    rcases le_total b c with h|h
    · rw [min_eq_left h,max_eq_left (sub_le_sub_left h a)]
    · rw [min_eq_right h,max_eq_right (sub_le_sub_left h a)]
  rw [spin_three,spin_two x y z hz,sub_low,sub_low]
  ring_nf

assert_kernel_only spin_three
assert_kernel_only spin_two
assert_kernel_only high_gap

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
