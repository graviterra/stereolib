import TetraStereo.Combinatorics.UniversalHingeTrade

/-!
# A fixed-size exact decision for the nine-bridge cage

The clearance input s is squared distance, measured in squared bond
lengths. A negative tolerance or squared clearance is invalid. No
square roots or general real quantifier elimination are needed.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Tolerance
open HexagonCage.Runtime

def accepts (δ s : ℚ) : Bool :=
  decide (0 ≤ s ∧ 0 < δ ∧
    if δ ≤ 4/21 then (s+4*δ)^2 ≤ 16*(8/3+2*δ)*δ
    else if δ < 2/3 then s ≤ 3*(8/3+2*δ)/4
    else s < 3)

theorem accepts_iff (δ s : ℚ) :
    accepts δ s = true ↔ 0 ≤ s ∧ Clear δ s := by
  rw [accepts,decide_eq_true_eq]
  refine and_congr_right fun hs => ?_
  have a : (0:ℝ) ≤ s := Rat.cast_nonneg.mpr hs
  rw [clearance_iff _ _ a]
  refine and_congr_right fun h => ?_
  split_ifs
  · have b : (0:ℝ) < δ := Rat.cast_pos.mpr h
    have pos : 0 ≤ (8/3+2*(δ:ℝ))*δ := by positivity
    have eq : ((s:ℝ)+4*δ)^2 ≤ 16*(8/3+2*(δ:ℝ))*δ ↔
        (s:ℝ) ≤ 4*Real.sqrt ((8/3+2*(δ:ℝ))*δ)-4*(δ:ℝ) := by
      rw [le_sub_iff_add_le,← sq_le_sq₀ (show 0 ≤ (s:ℝ)+4*δ by positivity)
        (show 0 ≤ 4*Real.sqrt ((8/3+2*(δ:ℝ))*δ) by positivity),mul_pow 4,
        Real.sq_sqrt pos]
      rw [show (4:ℝ)^2 = 16 by norm_num,← mul_assoc]
    rw [← eq]
    rw [← Rat.cast_le (K:=ℝ)]
    push_cast
    rfl
  · rw [← Rat.cast_le (K:=ℝ)]
    push_cast
    rfl
  norm_cast

/-- A fixed arithmetic template on two rational inputs. -/
def cutoffM (δ s : ℚ) := unitOp (accepts δ s)

theorem cutoffM_spec (δ s : ℚ) :
    ((cutoffM δ s).out = true ↔ 0 ≤ s ∧ Clear δ s) ∧ (cutoffM δ s).steps = 1 :=
  ⟨accepts_iff δ s,rfl⟩

theorem unit_clearance (δ : ℚ) :
    Clear δ 1 ↔ (Real.sqrt 178-13)/12 ≤ (δ:ℝ) := by
  have eq : accepts δ 1 = true ↔ Clear δ 1 := by simpa using accepts_iff δ 1
  rw [← eq,accepts,decide_eq_true_eq,and_iff_right (by norm_num : (0:ℚ) ≤ 1)]
  have sq : (Real.sqrt 178)^2 = 178 := Real.sq_sqrt (by norm_num)
  have lo : 13 < Real.sqrt 178 := by nlinarith [Real.sqrt_nonneg 178]
  have hi : Real.sqrt 178 < 14 := by nlinarith
  have equiv : ((1:ℚ)+4*δ)^2 ≤ 16*(8/3+2*δ)*δ ↔
      ((1:ℝ)+4*δ)^2 ≤ 16*(8/3+2*(δ:ℝ))*δ := by
    rw [← Rat.cast_le (K:=ℝ)]
    push_cast
    rfl
  rw [equiv]
  by_cases c : δ ≤ 4/21
  · rw [if_pos c]
    constructor
    · rintro ⟨h,r⟩
      have b : (0:ℝ) < δ := Rat.cast_pos.mpr h
      nlinarith
    intro h
    have b : (0:ℝ) < δ := by linarith
    exact ⟨Rat.cast_pos.mp b,by nlinarith⟩
  have pos : (4:ℚ)/21 < δ := not_le.mp c
  have gt : ((4/21:ℚ):ℝ) < δ := Rat.cast_lt.mpr pos
  push_cast at gt
  rw [if_neg c]
  split <;> constructor <;> intro <;> first | linarith | constructor <;> linarith

assert_kernel_only accepts_iff
assert_kernel_only cutoffM_spec
assert_kernel_only unit_clearance

#guard !accepts 0 0
#guard !accepts (28/1000) 1
#guard accepts (29/1000) 1
#guard accepts (4/21) (16/7)
#guard !accepts (4/21) (16/7+1/10000000)
#guard accepts (2/3) (3-1/10000000)
#guard !accepts (2/3) 3
end TetraStereo.Combinatorics.Universal.Hinge.Tolerance
