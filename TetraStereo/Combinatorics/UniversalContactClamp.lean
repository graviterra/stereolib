import TetraStereo.Combinatorics.UniversalContactClampReal
import TetraStereo.Combinatorics.UniversalContactSampling

/-!
# A rational upper endpoint for a single band of contact distances

Clamp the fixed geometric mean |a-b| to [lo,hi] and evaluate its one
event. The result, capped at H, dominates every feasible parameter
and preserves every earlier permission up to this endpoint. A contact
with no feasible parameter still returns an upper bound, so the final
permission check remains necessary.

Division is total as in `eventM`. When the denominator vanishes, the
event is 4, which cannot lower the input bound H in the feasible range.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonCage.Runtime Set

private def lowerM (x y : ℚ) : Meter ℚ :=
  (unitOp (decide (x ≤ y))).localOp fun ok => if ok then x else y

private def upperM (x y : ℚ) : Meter ℚ :=
  (unitOp (decide (x ≤ y))).localOp fun ok => if ok then y else x

private def magnitudeM (a b : ℚ) : Meter ℚ :=
  (unitOp (a-b)).next fun x =>
    (unitOp (decide (0 ≤ x))).both (unitOp (-x)) fun ok neg => if ok then x else neg

def clampM (H a b lo hi : ℚ) : Meter ℚ :=
  (magnitudeM a b).next fun r =>
  (lowerM hi r).next fun w =>
  (upperM lo w).next fun D =>
  (eventM a b D).next fun e => lowerM H e

variable (H a b lo hi : ℚ)

theorem clampM_steps : (clampM H a b lo hi).steps = 25 := rfl

theorem clampM_out : (clampM H a b lo hi).out =
    min H (eventM a b (max lo (min hi |a-b|))).out := by
  have mag : (magnitudeM a b).out = |a-b| := by
    rcases le_or_gt 0 (a-b) with h|h
    · simp [magnitudeM,Meter.next,unitOp,Meter.both,h,abs_of_nonneg h]
    simp [magnitudeM,Meter.next,unitOp,Meter.both,h.not_ge,abs_of_neg h]
  simp [clampM,Meter.next,mag,lowerM,upperM,Meter.localOp,unitOp,min_def,max_def]

theorem clampM_le : (clampM H a b lo hi).out ≤ H := by
  rw [clampM_out]
  exact min_le_left _ _

theorem clampM_real : ((clampM H a b lo hi).out : ℝ) =
    min (H:ℝ) (event a b (max (lo:ℝ) (min (hi:ℝ) |(a:ℝ)-b|))) := by
  rw [clampM_out,Rat.cast_min,eventM_real]
  push_cast
  rfl

variable {H a b lo hi} {T s : ℝ} {P : Bool}

theorem clampM_transfer (ha : 0 < a) (hb : 0 < b) (hH : (H:ℝ) ≤ T) (ht : T < 4)
    (ca : T ≤ 4-(a:ℝ)) (cb : T ≤ 4-(b:ℝ)) (hs : s ≤ (H:ℝ))
    (pass : branch T a b P s ∈ Icc (lo:ℝ) (hi:ℝ)) :
    s ≤ ((clampM H a b lo hi).out : ℝ) ∧
      ∀ t : ℝ, s ≤ t → t ≤ ((clampM H a b lo hi).out : ℝ) →
        branch T a b P t ∈ Icc (lo:ℝ) (hi:ℝ) := by
  rw [clampM_real]
  exact clamp_transfer (by exact_mod_cast ha) (by exact_mod_cast hb) hH ht ca cb hs pass

/-- The narrow bands on the two opposite branches stop at the same
parameter. A band containing the geometric mean reaches the full
limit. The last test exercises the zero-denominator convention. -/
theorem clampM_replay :
    (clampM 2 1 2 (1/3) (1/2)).out = 12/7 ∧
    (clampM 2 1 2 2 3).out = 12/7 ∧
    (clampM 2 1 2 (1/3) 3).out = 2 ∧
    (clampM 3 1 1 0 0).out = 3 := by
  decide +kernel

assert_kernel_only clampM_steps
assert_kernel_only clampM_le
assert_kernel_only clampM_real
assert_kernel_only clampM_transfer
assert_kernel_only clampM_replay

end TetraStereo.Combinatorics.Universal.Flip.Fan
