import TetraStereo.Combinatorics.UniversalStereo

/-!
# Clearance between two straight bonds from pair distances

A bilinear average of the four squared cross distances is exactly
the squared distance between two points of the segments plus the
two endpoint variances. Lower bounds on site distances can therefore
make the explicit segment intersection test redundant.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem point_variance (a b c : E) (s : ℝ) :
    ‖a+s • (b-a)-c‖^2 + s*(1-s)*‖a-b‖^2 = (1-s)*‖a-c‖^2+s*‖b-c‖^2 := by
  have h := norm_sub_sq_real (b-a) (c-a)
  rw [sub_sub_sub_cancel_right] at h
  rw [show a+s • (b-a)-c = s • (b-a)-(c-a) from by abel,norm_sub_sq_real,
    real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_sub_rev a b,
    norm_sub_rev a c]
  linear_combination -s * h

theorem segment_variance (a b c d : E) (s t : ℝ) :
    ‖(a+s • (b-a))-(c+t • (d-c))‖^2 + s*(1-s)*‖a-b‖^2 + t*(1-t)*‖c-d‖^2 =
      (1-s)*((1-t)*‖a-c‖^2+t*‖a-d‖^2)+s*((1-t)*‖b-c‖^2+t*‖b-d‖^2) := by
  have x := point_variance c d a t
  have y := point_variance c d b t
  rw [norm_sub_rev _ a,norm_sub_rev c a,norm_sub_rev d a] at x
  rw [norm_sub_rev _ b,norm_sub_rev c b,norm_sub_rev d b] at y
  rw [point_variance,← x,← y]
  ring

variable {a b c d : E} {l s t : ℝ}

private theorem mix_le {x y : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (x0 : l ≤ x) (y0 : l ≤ y) :
    l ≤ (1-s)*x+s*y := by
  linarith only [mul_le_mul_of_nonneg_left x0 (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left y0 hs.1]

theorem segment_bound (ac : l ≤ ‖a-c‖^2) (ad : l ≤ ‖a-d‖^2)
    (bc : l ≤ ‖b-c‖^2) (bd : l ≤ ‖b-d‖^2)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    l-s*(1-s)*‖a-b‖^2-t*(1-t)*‖c-d‖^2 ≤ ‖(a+s • (b-a))-(c+t • (d-c))‖^2 := by
  have m := mix_le hs (mix_le ht ac ad) (mix_le ht bc bd)
  rw [← segment_variance] at m
  linarith only [m]

theorem segment_clearance (ac : l ≤ ‖a-c‖^2) (ad : l ≤ ‖a-d‖^2)
    (bc : l ≤ ‖b-c‖^2) (bd : l ≤ ‖b-d‖^2)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    l-(‖a-b‖^2+‖c-d‖^2)/4 ≤ ‖(a+s • (b-a))-(c+t • (d-c))‖^2 := by
  linarith only [segment_bound ac ad bc bd hs ht,
    sq_nonneg ((s-1/2)*‖a-b‖),sq_nonneg ((t-1/2)*‖c-d‖)]

theorem segment_separated {a b c d : V} (gap : (‖a-b‖^2+‖c-d‖^2)/4 < l)
    (ac : l ≤ ‖a-c‖^2) (ad : l ≤ ‖a-d‖^2) (bc : l ≤ ‖b-c‖^2) (bd : l ≤ ‖b-d‖^2) :
    UniversalStereo.Separated a b c d := by
  intro s t hs ht e
  have h := segment_clearance ac ad bc bd hs ht
  rw [e,sub_self,norm_zero] at h
  linarith

theorem unit_separated {a b c d : V} (ab : ‖a-b‖ = 1) (cd : ‖c-d‖ = 1)
    (ac : 1 ≤ ‖a-c‖) (ad : 1 ≤ ‖a-d‖) (bc : 1 ≤ ‖b-c‖) (bd : 1 ≤ ‖b-d‖) :
    UniversalStereo.Separated a b c d :=
  segment_separated (l:=1) (by rw [ab,cd]; norm_num) (by nlinarith)
    (by nlinarith) (by nlinarith) (by nlinarith)

assert_kernel_only point_variance
assert_kernel_only segment_variance
assert_kernel_only segment_bound
assert_kernel_only segment_clearance
assert_kernel_only segment_separated
assert_kernel_only unit_separated
end TetraStereo.Combinatorics.Universal.Packing
