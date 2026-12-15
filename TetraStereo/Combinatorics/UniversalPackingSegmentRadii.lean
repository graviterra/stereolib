import TetraStereo.Combinatorics.UniversalPackingSegmentSharp

/-!
# Clearance with site-dependent radii

Each bond length is bounded by a factor γ times the sum of its two
radii. At a segment point the weighted mean of the squared endpoint
radii exceeds the corresponding bond variance by a perfect square.
Consequently each of the four cross pairs can be tested separately,
using the radii at that pair only.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b c d : E} {x y z w γ l s t : ℝ}

private theorem weighted {i j k m : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ac : x ≤ i) (ad : y ≤ j) (bc : z ≤ k) (bd : w ≤ m) :
    (1-s)*((1-t)*x+t*y)+s*((1-t)*z+t*w) ≤ (1-s)*((1-t)*i+t*j)+s*((1-t)*k+t*m) := by
  have sn := hs.1
  have tn := ht.1
  have sp := sub_nonneg.mpr hs.2
  have tp := sub_nonneg.mpr ht.2
  gcongr

theorem radii_clearance (ab : ‖a-b‖^2 ≤ γ^2*(x+y)^2) (cd : ‖c-d‖^2 ≤ γ^2*(z+w)^2)
    (ac : l+γ^2*(x^2+z^2) ≤ ‖a-c‖^2) (ad : l+γ^2*(x^2+w^2) ≤ ‖a-d‖^2)
    (bc : l+γ^2*(y^2+z^2) ≤ ‖b-c‖^2) (bd : l+γ^2*(y^2+w^2) ≤ ‖b-d‖^2)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    l+γ^2*(((1-s)*x-s*y)^2+((1-t)*z-t*w)^2) ≤ ‖(a+s • (b-a))-(c+t • (d-c))‖^2 := by
  have cross := weighted hs ht ac ad bc bd
  rw [← segment_variance] at cross
  linarith only [cross,mul_le_mul_of_nonneg_left ab (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)),
    mul_le_mul_of_nonneg_left cd (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]

/-- No bound on the radius ratio is needed for touching or overlapping endpoints. -/
theorem contact_clearance (ab : ‖a-b‖ ≤ x+y) (cd : ‖c-d‖ ≤ z+w)
    (ac : x+z ≤ ‖a-c‖) (ad : x+w ≤ ‖a-d‖) (bc : y+z ≤ ‖b-c‖) (bd : y+w ≤ ‖b-d‖)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((1-s)*x-s*y)^2+((1-t)*z-t*w)^2+2*((1-s)*x+s*y)*((1-t)*z+t*w) ≤
      ‖(a+s • (b-a))-(c+t • (d-c))‖^2 := by
  have cross := weighted hs ht (pow_le_pow_left₀ (add_nonneg hx hz) ac 2)
    (pow_le_pow_left₀ (add_nonneg hx hw) ad 2) (pow_le_pow_left₀ (add_nonneg hy hz) bc 2)
    (pow_le_pow_left₀ (add_nonneg hy hw) bd 2)
  rw [← segment_variance] at cross
  linarith only [cross,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ab 2)
    (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) cd 2)
    (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]

private theorem mix_pos (hx : 0 < x) (hy : 0 < y) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < (1-s)*x+s*y := by
  rcases hs.1.eq_or_lt with e | h
  · simpa [← e] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hx.le) (mul_pos h hy)

theorem contact_separated {a b c d : V} (ab : ‖a-b‖ ≤ x+y) (cd : ‖c-d‖ ≤ z+w)
    (ac : x+z ≤ ‖a-c‖) (ad : x+w ≤ ‖a-d‖) (bc : y+z ≤ ‖b-c‖) (bd : y+w ≤ ‖b-d‖)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    UniversalStereo.Separated a b c d := by
  intro s t hs ht e
  have h := contact_clearance ab cd ac ad bc bd hx.le hy.le hz.le hw.le hs ht
  rw [e,sub_self,norm_zero] at h
  linarith only [h,sq_nonneg ((1-s)*x-s*y),sq_nonneg ((1-t)*z-t*w),
    mul_pos (mix_pos hx hy hs) (mix_pos hz hw ht)]

assert_kernel_only radii_clearance
assert_kernel_only contact_clearance
assert_kernel_only contact_separated
end TetraStereo.Combinatorics.Universal.Packing
