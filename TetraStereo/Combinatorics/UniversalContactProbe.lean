import TetraStereo.Combinatorics.UniversalContactNested

/-!
# A single contact that detects the final parameter

For tip parameters 1 and 2, cap the squared distance by the opposite
branch at w. Equal signs remain possible for all s ≤ w. Opposite signs
pass this same test only at w, including when the two roots meet there.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

/-- A positive squared contact distance uniquely determines the base,
even without knowing which branch produced it. -/
theorem branch_recovers_base {a b H s t : ℝ} {P Q : Bool}
    (ha : 0 < a) (hb : 0 < b) (ht : H < 4) (ca : H ≤ 4-a) (cb : H ≤ 4-b)
    (cs : s ≤ H) (ct : t ≤ H) (pos : 0 < branch H a b Q t)
    (eq : branch H a b P s = branch H a b Q t) : s = t := by
  have x := branch_circle ha hb ht ca cb cs P
  have y := branch_circle ha hb ht ca cb ct Q
  rw [eq] at x
  have ne : 4*a*b-(a+b-branch H a b Q t)^2 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at y
    exact (show 0 < 4*a*b*branch H a b Q t by positivity).ne y
  exact sub_right_injective (show 4 - s = 4 - t from mul_right_cancel₀ ne (x.trans y.symm))

theorem probe_iff {s w : ℝ} (le : s ≤ w) (cap : w ≤ 2) (b : Bool) :
    branch 2 1 2 b s ∈ Set.Icc 0 (branch 2 1 2 false w) ↔ b = true ∨ s = w := by
  have ha : (0:ℝ) < 1 := by norm_num
  have hb : (0:ℝ) < 2 := by norm_num
  have ht : (2:ℝ) < 4 := by norm_num
  have ca : (2:ℝ) ≤ 4-1 := by norm_num
  have cb : (2:ℝ) ≤ 4-2 := by norm_num
  have high := (branch_bounds ha hb ht ca cb cap).2
  rw [Set.mem_Icc,and_iff_right (branch_nonneg ha hb ht ca cb (le.trans cap) b)]
  cases b with
  | true =>
    exact iff_of_true (((branch_bounds ha hb ht ca cb (le.trans cap)).1).trans high) (.inl rfl)
  | false =>
    have pos := lt_of_lt_of_le (show (0:ℝ) < |1-2| by norm_num) high
    constructor
    · intro ok
      exact .inr (branch_recovers_base ha hb ht ca cb (le.trans cap) cap pos
        (le_antisymm ok (branch_mono ha hb ht ca cb le cap).2))
    rintro (h | rfl)
    · contradiction
    exact le_rfl

assert_kernel_only branch_recovers_base
assert_kernel_only probe_iff
end TetraStereo.Combinatorics.Universal.Flip.Fan
