import TetraStereo.Combinatorics.UniversalModeReduction

/-! # Distance between two translated chords

The same formula applies to mean squared distances for an arbitrary
placement and to each pointwise squared gap in its translation lift.
Intersections in the lift are forced at identical parameters everywhere.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip Matrix
open scoped InnerProductSpace
noncomputable section

variable {I J : Type} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def atTime (x y : E) (s : ℝ) := x + s • (y-x)

theorem to_point (x y z : E) (s : ℝ) :
    ‖atTime x y s - z‖^2 =
      (1-s)*‖x-z‖^2 + s*‖y-z‖^2 - s*(1-s)*‖x-y‖^2 := by
  rw [show atTime x y s - z = (x-z) - s • (x-y) from by unfold atTime; module]
  rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right]
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm z x,real_inner_comm z y]
  ring

theorem chord_square (x y z w : E) (s t : ℝ) :
    ‖atTime x y s - atTime z w t‖^2 =
      (1-s)*(1-t)*‖x-z‖^2 + (1-s)*t*‖x-w‖^2 + s*(1-t)*‖y-z‖^2 + s*t*‖y-w‖^2 -
      s*(1-s)*‖x-y‖^2 - t*(1-t)*‖z-w‖^2 := by
  rw [to_point,norm_sub_rev x,norm_sub_rev y,to_point,to_point,
    norm_sub_rev z x,norm_sub_rev w x,norm_sub_rev z y,norm_sub_rev w y]
  ring

variable [AddCommGroup I]

def gap (d : I → ℝ) (r k : I) (s t : ℝ) :=
  ((1-s)*(1-t) + s*t)*d k + (1-s)*t*d (k+r) + s*(1-t)*d (k-r) -
    (s*(1-s) + t*(1-t))*d r

def spokes (i r k : I) : Quad I := (i,i+r,i+k,i+k+r)

def offset (p : I → E) (i r k : I) (s t : ℝ) :=
  atTime (p i) (p (i+r)) s - atTime (p (i+k)) (p (i+k+r)) t

omit [Fintype I] in
theorem offset_sq {p : I → E} {d : I → ℝ} (h : Table d p) (i r k : I) (s t : ℝ) :
    ‖offset p i r k s t‖^2 = gap d r k s t := by
  unfold offset gap
  rw [chord_square,h,h,h,h,h,h,show i+k+r-i=k+r from by abel,
    show i+k-(i+r)=k-r from by abel,show i+k+r-(i+r)=k from by abel,
    add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left]
  ring

theorem mean_gap (p : I → V) (r k : I) (s t : ℝ) :
    (∑ i, ‖offset p i r k s t‖^2) / (Fintype.card I : ℝ) = gap (profile p) r k s t := by
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let a := (Real.sqrt (Fintype.card I : ℝ))⁻¹
  have eq (i : I) : offset (lift p) 0 r k s t i = a • offset p i r k s t := by
    simp only [offset,atTime,lift,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,zero_add,
      add_comm r i,add_comm k i,show k+r+i = i+k+r from by abel]
    unfold a
    module
  rw [← offset_sq (lift_table p) 0,← real_inner_self_eq_norm_sq,PiLp.inner_apply,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq,real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  unfold a
  rw [inv_pow,Real.sq_sqrt pos.le,div_eq_mul_inv,mul_comm]

theorem forced (p : I → V) (r k : I) (s t : ℝ) :
    gap (profile p) r k s t = 0 ↔ ∀ i, offset p i r k s t = 0 := by
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← mean_gap,div_eq_zero_iff,or_iff_left pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp

assert_kernel_only to_point
assert_kernel_only chord_square
assert_kernel_only offset_sq
assert_kernel_only mean_gap
assert_kernel_only forced
end
end TetraStereo.Combinatorics.Universal.Mode
