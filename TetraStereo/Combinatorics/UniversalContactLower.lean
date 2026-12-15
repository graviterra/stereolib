import TetraStereo.Combinatorics.UniversalContactScale

/-!
# Encoding a lower threshold by one contact

Below the common cap w, equal signs always pass. Opposite signs pass
exactly on the closed interval from the selected threshold t to w.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
open Set

noncomputable def lower (w : ℝ) (cap : w < 4) (t : ℝ) : Band :=
  { detector w cap with hi := branch w ((4-w)/3) (2*((4-w)/3)) false t }

theorem lower_fits {s t w : ℝ} (ls : s ≤ w) (lt : t ≤ w) (cap : w < 4) (p : Bool) :
    (lower w cap t).Fits s p ↔ p = true ∨ t ≤ s := by
  let C := detector w cap
  change s ≤ w ∧ branch C.H C.a C.b p s ∈ Icc 0 (branch C.H C.a C.b false t) ↔ _
  rw [and_iff_right ls,mem_Icc,and_iff_right (branch_nonneg C.ha C.hb C.ht C.ca C.cb ls p)]
  cases p with
  | true =>
    have low := (branch_bounds C.ha C.hb C.ht C.ca C.cb ls).1
    have high := (branch_bounds C.ha C.hb C.ht C.ca C.cb lt).2
    exact iff_of_true (low.trans high) (.inl rfl)
  | false =>
    constructor
    · intro ok
      right
      rcases le_total t s with done | st
      · exact done
      have top : branch C.H C.a C.b false w = 4-w := scaled_root cap
      have pos : 0 < branch C.H C.a C.b false t :=
        lt_of_lt_of_le (top.symm ▸ sub_pos.mpr cap)
          (branch_mono C.ha C.hb C.ht C.ca C.cb lt le_rfl).2
      exact (branch_recovers_base C.ha C.hb C.ht C.ca C.cb ls lt pos
        (le_antisymm ok (branch_mono C.ha C.hb C.ht C.ca C.cb st lt).2)).ge
    rintro (h | ts)
    · contradiction
    exact (branch_mono C.ha C.hb C.ht C.ca C.cb ts ls).2

assert_kernel_only lower_fits
end TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
