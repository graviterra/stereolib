import TetraStereo.Combinatorics.UniversalContactJoin
import TetraStereo.Combinatorics.UniversalContactProbe

/-!
# An interval contact detecting an arbitrary cap below four

Set d = (4-w)/3. The two parameters d and 2d are distinct and
strictly below the squared circle diameter even at w. At that point
the larger squared distance is exactly 3d. This yields a detector
with rational data whenever the cap is rational.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
open Set

noncomputable def detector (w : ℝ) (cap : w < 4) : Band where
  H := w
  a := (4-w)/3
  b := 2*((4-w)/3)
  lo := 0
  hi := 4-w
  ha := by linarith
  hb := by linarith
  ht := cap
  ca := by linarith
  cb := by linarith

theorem scaled_root {w : ℝ} (cap : w < 4) :
    branch w ((4-w)/3) (2*((4-w)/3)) false w = 4-w := by
  let d := (4-w)/3
  have pos : 0 < 4-w := sub_pos.mpr cap
  have sqr : 4*d*(2*d)*(4-w-d)*(4-w-2*d) = (4*d^2)^2 := by unfold d; ring
  change branch w d (2*d) false w = _
  simp only [branch,min_self,sqr,Real.sqrt_sq (show 0 ≤ 4*d^2 by positivity),
    Bool.false_eq_true,↓reduceIte]
  rw [show 2*d*(2*d) + -(4*d^2) = 0 by ring,zero_div,sub_zero]
  unfold d
  ring

theorem detector_fits {s w : ℝ} (le : s ≤ w) (cap : w < 4) (p : Bool) :
    (detector w cap).Fits s p ↔ p = true ∨ s = w := by
  let C := detector w cap
  have bound := branch_bounds C.ha C.hb C.ht C.ca C.cb le_rfl
  have top : branch C.H C.a C.b false w = 4-w := scaled_root cap
  have pos : 0 < branch C.H C.a C.b false w := top.symm ▸ sub_pos.mpr cap
  change s ≤ w ∧ branch C.H C.a C.b p s ∈ Icc 0 (4-w) ↔ _
  rw [and_iff_right le,Set.mem_Icc,and_iff_right (branch_nonneg C.ha C.hb C.ht C.ca C.cb le p)]
  rw [← top]
  cases p with
  | true =>
    exact iff_of_true (((branch_bounds C.ha C.hb C.ht C.ca C.cb le).1).trans bound.2) (.inl rfl)
  | false =>
    constructor
    · intro ok
      exact .inr (branch_recovers_base C.ha C.hb C.ht C.ca C.cb le le_rfl pos
        (le_antisymm ok (branch_mono C.ha C.hb C.ht C.ca C.cb le le_rfl).2))
    rintro (h | rfl)
    · contradiction
    exact le_rfl

assert_kernel_only scaled_root
assert_kernel_only detector_fits
end TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
