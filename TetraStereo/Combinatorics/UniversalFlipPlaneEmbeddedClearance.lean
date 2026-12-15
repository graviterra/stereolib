import TetraStereo.Combinatorics.UniversalFlipPlaneEmbedded

/-!
# Opposite bond clearance from the squared distance intervals

Interpolating the squared distances twice gives a quantitative lower
bound on the distance between all points on opposite bonds. A family
of disphenoids attains it when the two diagonals have a common squared
length d between L-l and L+l.
-/

namespace TetraStereo.Combinatorics.Universal.FlipPlane

open HexagonStrip Set
open scoped InnerProductSpace

variable {A B C D : V} {s t l L : ℝ}

private theorem blend_sq (A B P : V) (s : ℝ) :
    ‖A + s • (B-A) - P‖^2 =
      (1-s)*‖A-P‖^2 + s*‖B-P‖^2 - s*(1-s)*‖A-B‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_add_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

private theorem blend_bound {P : V} {a b : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (ha : a ≤ ‖A-P‖^2) (hb : b ≤ ‖B-P‖^2) (hab : ‖A-B‖^2 ≤ L) :
    (1-s)*a + s*b - s*(1-s)*L ≤ ‖A + s • (B-A) - P‖^2 := by
  rw [blend_sq]
  have hs' := sub_nonneg.mpr hs.2
  exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left ha hs')
    (mul_le_mul_of_nonneg_left hb hs.1)) (mul_le_mul_of_nonneg_left hab (mul_nonneg hs.1 hs'))

/-- Every pair of points on opposite edges obeys a squared clearance
bound controlled by the shorter squared diagonal and the edge band. -/
theorem clearance
    (ab : ‖A-B‖^2 ∈ Icc l L) (bc : ‖B-C‖^2 ∈ Icc l L)
    (cd : ‖C-D‖^2 ∈ Icc l L) (da : ‖D-A‖^2 ∈ Icc l L)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    min l ((min (‖A-C‖^2) (‖B-D‖^2) - (L-l))/2) ≤
      ‖A + s • (B-A) - (C + t • (D-C))‖^2 := by
  let d := min (‖A-C‖^2) (‖B-D‖^2)
  let m := min l ((d - (L-l))/2)
  rcases le_total m 0 with neg|pos
  · exact neg.trans (sq_nonneg _)
  have ml : m ≤ l := min_le_left _ _
  have md : 2*m+L-l ≤ d := by
    have h : m ≤ (d - (L-l))/2 := min_le_right _ _
    linarith only [h]
  have ac : 2*m+L-l ≤ ‖C-A‖^2 := by
    rw [norm_sub_rev]
    exact md.trans (min_le_left _ _)
  have bd : 2*m+L-l ≤ ‖D-B‖^2 := by
    rw [norm_sub_rev]
    exact md.trans (min_le_right _ _)
  have cb : l ≤ ‖C-B‖^2 := by rw [norm_sub_rev]; exact bc.1
  have a := blend_bound ht ac da.1 cd.2
  have b := blend_bound ht cb bd cd.2
  rw [norm_sub_rev] at a b
  apply le_trans _ (blend_bound hs a b ab.2)
  have hm := add_nonneg (sub_nonneg.mpr (ab.1.trans ab.2)) pos
  change m ≤ _
  linarith only [mul_nonneg hm (sq_nonneg (1-s-t)),mul_nonneg (sub_nonneg.mpr ml) (sq_nonneg (s-t))]

/-- Uniform squared clearance for both pairs of opposite edges. -/
theorem Fits.clearance {u U v W : ℝ} {p : Pose}
    (hp : Fits l L u U v W p) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    min l ((min u v - (L-l))/2) ≤
      ‖p 0 + s • (p 1-p 0) - (p 2 + t • (p 3-p 2))‖^2 ∧
    min l ((min u v - (L-l))/2) ≤
      ‖p 1 + s • (p 2-p 1) - (p 3 + t • (p 0-p 3))‖^2 := by
  obtain ⟨a,b,c,d,e,f⟩ := hp
  constructor
  · apply le_trans _ (FlipPlane.clearance a b c d hs ht)
    gcongr
    · exact e.1
    exact f.1
  apply le_trans _ (FlipPlane.clearance b c d a hs ht)
  rw [min_comm u v,norm_sub_rev (p 2) (p 0)]
  gcongr
  · exact f.1
  exact e.1

assert_kernel_only clearance
assert_kernel_only Fits.clearance

end TetraStereo.Combinatorics.Universal.FlipPlane
