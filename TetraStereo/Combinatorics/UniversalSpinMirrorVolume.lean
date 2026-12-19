import TetraStereo.Combinatorics.UniversalSpinMirrorSectors
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# A cubic volume difference and the four-site reflection character

All edge inputs are squared lengths. The identities in this file concern
polynomials, independently of whether a given tetrahedron exists. The
scalar sector table supplies the spin data. Reversing the deviations
about the mean changes the base lengths, unlike reflecting a fixed pose.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.MirrorVolume
open MirrorSectors MirrorSectors.Sector

def areaSq (u v w : ℝ) := (2*u*v + 2*v*w + 2*w*u - u^2 - v^2 - w^2) / 16

def volumeSq (u v w r : ℝ) := (16*r*areaSq u v w - u*v*w) / 144

theorem area_equal (a x y z : ℝ) (h : x + y + z = 0) :
    areaSq (a+x) (a+y) (a+z) = areaSq (a-x) (a-y) (a-z) := by
  rw [show z = -x-y by linarith, areaSq, areaSq]
  ring

/-- The contribution of the common fourth-site distance cancels. -/
theorem volume_difference (a x y z r : ℝ) (h : x + y + z = 0) :
    volumeSq (a+x) (a+y) (a+z) r - volumeSq (a-x) (a-y) (a-z) r = -x*y*z/72 := by
  rw [volumeSq, volumeSq, area_equal a x y z h, show z = -x-y by linarith]
  ring

/-- Among these pairs, equal squared volumes occur exactly when reversing
the deviations simply relabels the three base edges. -/
theorem volume_eq_iff_perm (a x y z r : ℝ) (h : x + y + z = 0) :
    volumeSq (a+x) (a+y) (a+z) r = volumeSq (a-x) (a-y) (a-z) r ↔
      List.Perm [a+x, a+y, a+z] [a-x, a-y, a-z] := by
  constructor
  · intro he
    have hz : x*y*z = 0 := by linarith [volume_difference a x y z r h]
    rcases mul_eq_zero.mp hz with hxy|hz
    · rcases mul_eq_zero.mp hxy with hx|hy
      · rw [hx, show z = -y by linarith, add_zero, sub_zero, ← sub_eq_add_neg, sub_neg_eq_add]
        exact List.Perm.cons _ (List.Perm.swap _ _ [])
      · rw [hy, show z = -x by linarith, add_zero, sub_zero, ← sub_eq_add_neg, sub_neg_eq_add]
        exact List.reverse_perm [a-x, a, a+x]
    · rw [hz, show y = -x by linarith, add_zero, sub_zero, ← sub_eq_add_neg, sub_neg_eq_add]
      exact List.Perm.swap _ _ [a]
  · intro hp
    have he := hp.prod_eq
    simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] at he
    rw [volumeSq, volumeSq, area_equal a x y z h, he]

def mean (t : ℝ) := 3*t^2 + 1
def base (t : ℝ) := mean t - t
def side (t : ℝ) := mean t + t/2
def area (t : ℝ) := areaSq (base t) (side t) (side t)
def volume (t : ℝ) := volumeSq (base t) (side t) (side t) 6

theorem area_even (t : ℝ) : area t = area (-t) := by
  simpa [area, base, side, mean, sub_eq_add_neg, neg_div] using
    area_equal (mean t) (-t) (t/2) (t/2) (by ring)

theorem cubic (t : ℝ) : volume t - volume (-t) = t^3 / 288 := by
  have h := volume_difference (mean t) (-t) (t/2) (t/2) 6 (by ring)
  rw [show - -t * (t/2) * (t/2) / 72 = t^3 / 288 by ring] at h
  simpa [volume, base, side, mean, sub_eq_add_neg, neg_div] using h

theorem twisted_cube (t : ℝ) :
    (twisted t - twisted (-t))^3 = -497664 * (volume t - volume (-t)) := by
  rw [twisted_difference, cubic]
  ring

/-- For this family, the difference of the two squared volumes alone
recovers the full set of minimizing labels, including both ties. -/
theorem ground_by_volume (t : ℝ) (s : Sector) :
    Ground t s ↔ (s = a0 ∧ volume t - volume (-t) ≤ -1/2304) ∨
      (s = b0 ∧ 1/2304 ≤ volume t - volume (-t)) ∨
      (s = c1 ∧ -1/2304 ≤ volume t - volume (-t) ∧ volume t - volume (-t) ≤ 1/2304) := by
  have cube (x y : ℝ) : x ≤ y ↔ x^3 ≤ y^3 :=
    (Odd.pow_le_pow (show Odd 3 from ⟨1, rfl⟩)).symm
  rw [ground_iff, cubic, cube t (-1/2), cube (1/2) t, cube (-1/2) t, cube t (1/2)]
  refine or_congr (and_congr_right fun _ => ?_)
    (or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => and_congr ?_ ?_))
  all_goals constructor <;> intro h <;> linarith

assert_kernel_only area_equal
assert_kernel_only volume_difference
assert_kernel_only volume_eq_iff_perm
assert_kernel_only area_even
assert_kernel_only cubic
assert_kernel_only twisted_cube
assert_kernel_only ground_by_volume

end TetraStereo.Combinatorics.SpinReturn.MirrorVolume
