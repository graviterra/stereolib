import TetraStereo.Combinatorics.UniversalFlipCutSegment
import TetraStereo.Combinatorics.UniversalFlipLiftFaceArea

/-!
# Triangular joints under interpolation of squared distances

A lower bound on the unsigned area of a shared face is preserved
throughout a segment in squared distances. Each component tetrahedron
can independently be placed with either weak orientation.
-/

namespace TetraStereo.Combinatorics.Universal.Flip

open HexagonStrip UniversalStereo
open scoped InnerProductSpace

private theorem mixed_lower {a b c d e f k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hk : 0 ≤ k) (hp : k ≤ a*b - c^2) (hq : k ≤ d*e - f^2) :
    2*(c*f+k) ≤ a*e+d*b := by
  have h := mul_le_mul (show c^2+k ≤ a*b by linarith only [hp])
    (show f^2+k ≤ d*e by linarith only [hq]) (add_nonneg (sq_nonneg _) hk) (mul_nonneg ha hb)
  have sq : (2*(c*f+k))^2 ≤ (a*e+d*b)^2 := by
    nlinarith only [h,sq_nonneg (a*e-d*b),mul_nonneg hk (sq_nonneg (c-f))]
  exact le_of_sq_le_sq sq (add_nonneg (mul_nonneg ha he) (mul_nonneg hd hb))

private theorem det_blend {a b c d e f k t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hk : 0 ≤ k) (hp : k ≤ a*b - c^2) (hq : k ≤ d*e - f^2)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    k ≤ ((1-t)*a+t*d)*((1-t)*b+t*e) - ((1-t)*c+t*f)^2 := by
  have h := mixed_lower ha hb hd he hk hp hq
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left h (mul_nonneg (sub_nonneg.mpr ht.2) ht.1),
    mul_le_mul_of_nonneg_left hq (sq_nonneg t)]

private theorem inner_lengths (p : Pose) :
    ⟪p 1-p 0,p 2-p 0⟫_ℝ = (lengths p 1 0 + lengths p 2 0 - lengths p 1 2)/2 := by
  have h := norm_sub_sq_real (p 1-p 0) (p 2-p 0)
  rw [sub_sub_sub_cancel_right] at h
  unfold lengths
  linarith only [h]

/-- Quantitative preservation of a common lower bound on four times
the squared area. No lower bound on the volume is needed. -/
theorem area_floor_blend {p q r : Pose} {t a : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hp : a ≤ area p) (hq : a ≤ area q)
    (hr : lengths r = blend (lengths p) (lengths q) t) : a ≤ area r := by
  have mix : ⟪r 1-r 0,r 2-r 0⟫_ℝ =
      (1-t)*⟪p 1-p 0,p 2-p 0⟫_ℝ + t*⟪q 1-q 0,q 2-q 0⟫_ℝ := by
    rw [inner_lengths,inner_lengths,inner_lengths,hr]
    unfold blend
    ring
  change a ≤ lengths r 1 0 * lengths r 2 0 - ⟪r 1-r 0,r 2-r 0⟫_ℝ^2
  rw [hr,mix]
  exact det_blend (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) ha hp hq ht

theorem area_blend {p q r : Pose} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < area p) (hq : 0 < area q)
    (hr : lengths r = blend (lengths p) (lengths q) t) : 0 < area r :=
  (lt_min hp hq).trans_le (area_floor_blend ht (lt_min hp hq).le (min_le_left _ _)
    (min_le_right _ _) hr)

theorem marked_pose (p : Pose) (b : Bool) :
    ∃ q, lengths q = lengths p ∧ (if b then 0 ≤ orient q else orient q ≤ 0) := by
  have hlen : lengths (-p) = lengths p := by
    funext i j
    change ‖-p i - -p j‖^2 = _
    rw [neg_sub_neg,norm_sub_rev]
    rfl
  have hneg : orient (-p) = -orient p := by
    simp [orient,volumeAt,det]
    ring
  cases b
  · rcases le_total (orient p) 0 with h|h
    · exact ⟨p,rfl,h⟩
    exact ⟨-p,hlen,by simpa [hneg] using h⟩
  rcases le_total 0 (orient p) with h|h
  · exact ⟨p,rfl,h⟩
  exact ⟨-p,hlen,by simpa [hneg] using h⟩

assert_kernel_only area_floor_blend
assert_kernel_only area_blend
assert_kernel_only marked_pose

end TetraStereo.Combinatorics.Universal.Flip
