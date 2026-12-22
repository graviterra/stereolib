import TetraStereo.Combinatorics.FourLawSZTriangle

/-! Degree six from centered moments with aligned pairs. -/
namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)}

theorem Aligned.cubic (a : Aligned X Y)
    (eight : Visible X Y 8) (ten : Visible X Y 10)
    (diff : (C X 2)^2 ≠ (C Y 2)^2) :
    (B X 0 * C X 4 - 3*B X 2 * C X 2)^2 =
      (9*(B X 2)^2-6*B X 0*B X 4)*(C Y 2)^2 := by
  have low (i : ℕ) (hi : i < 2) : C X i = 0 ∧ C Y i = 0 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ⟨C_zero a.cx,C_zero a.cy⟩
    · exact ⟨C_odd a.two _ odd_one,C_odd a.two _ odd_one⟩
  have plus : Starts (C X + C Y) 2 := by
    constructor
    · intro i hi
      rw [Pi.add_apply,(low i hi).1,(low i hi).2,add_zero]
    · intro e
      rw [Pi.add_apply] at e
      apply diff
      linear_combination (C X 2 - C Y 2) * e
  have minus : Starts (C X - C Y) 2 := by
    constructor
    · intro i hi
      rw [Pi.sub_apply,(low i hi).1,(low i hi).2,sub_self]
    · intro e
      exact diff (congrArg (· ^ 2) (sub_eq_zero.mp e))
  obtain ⟨early,six⟩ := scalar a.two a.pairs a.unit plus minus
  have e := mixed a.pairs 2 4 eight
  rw [early 2 (by decide),sub_self,mul_zero,add_zero] at e
  have t := mixed a.pairs 4 4 ten
  apply triangle_square (d := D X 4 - D Y 4) a.two diff _ e
  · apply mul_left_cancel₀ a.two
    linear_combination t
  · rw [show 2+2 = 4 by decide,show Nat.choose 4 2 = 6 by decide,Nat.cast_ofNat] at six
    linear_combination six

/-- The normalizing factors cancel. This is equation (5) of TRIANGULAR
in ordinary power sums, so the proof also avoids division by factorials. -/
theorem Aligned.cubic_raw (a : Aligned X Y)
    (eight : Visible X Y 8) (ten : Visible X Y 10)
    (diff : (S X 3)^2 ≠ (S Y 3)^2) :
    (X.card * S X 5 - 4*S X 2*S X 3)^2 =
      -12 * X.card * S X 4 * (S Y 3)^2 := by
  have nz := mul_ne_zero a.two a.nz
  have hd : (C X 2)^2 ≠ (C Y 2)^2 := by
    rw [expandC2 a.cx,expandC2 a.cy,← a.size,mul_pow _ (S X 3),mul_pow _ (S Y 3)]
    exact fun h => diff (mul_left_cancel₀ (pow_ne_zero 2 nz) h)
  have eq := a.cubic eight ten hd
  rw [B_zero,expandC4 a.cx,B_two a.cx,expandC2 a.cx,expandB4 a.cx,
    expandC2 a.cy,← a.size] at eq
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero nz a.nz))
  linear_combination eq

assert_kernel_only Aligned.cubic
assert_kernel_only Aligned.cubic_raw
#print axioms Aligned.cubic_raw
end
end TetraStereo.Four.Midpoint
