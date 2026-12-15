import TetraStereo.Combinatorics.UniversalFlipPlaneFrame

/-!
# A sharp planar crossing bound for a four-membered ring

With all four squared edge lengths in [l,L], suppose each squared
diagonal exceeds L−l. In every planar configuration the diagonals
intersect in their interiors, and their squared lengths sum to at
least 4l. No convexity assumption is required. The lower bound keeps
the sharp constant despite the freedom to vary the edges.
-/

namespace TetraStereo.Combinatorics.Universal.FlipPlane

open HexagonStrip Set
open scoped InnerProductSpace

variable {A B C D : V} {l L : ℝ}

private theorem difference {u v : ℝ} (hu : u ∈ Icc l L) (hv : v ∈ Icc l L) :
    |u-v| ≤ L-l := by
  rw [abs_le]
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

section Band

variable (flat : det (B-A) (C-A) (D-A) = 0)
    (ac : L-l < ‖A-C‖^2) (bd : L-l < ‖B-D‖^2)
    (ab : ‖A-B‖^2 ∈ Icc l L) (bc : ‖B-C‖^2 ∈ Icc l L)
    (cd : ‖C-D‖^2 ∈ Icc l L) (da : ‖D-A‖^2 ∈ Icc l L)

include flat ac bd ab bc cd da

private theorem frame :
    ∃ a b : ℝ, |a| < 1 ∧ |b| < 1 ∧ A+C-(B+D) = a • (A-C) + b • (B-D) := by
  obtain ⟨pq,mq,pr,mr,_,_⟩ := diagonal_dots A B C D
  apply coefficients
  · rw [diagonal_volume,flat,mul_zero]
  · apply lt_of_le_of_lt _ ac
    apply sum_abs
    · rw [pq]; exact difference da cd
    rw [mq]; exact difference bc ab
  apply lt_of_le_of_lt _ bd
  apply sum_abs
  · rw [pr]; exact difference da ab
  rw [mr]; exact difference bc cd

theorem crossing :
    ∃ s ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1, A + s • (C-A) = B + t • (D-B) := by
  obtain ⟨a,b,ha,hb,h⟩ := frame flat ac bd ab bc cd da
  refine ⟨(1+a)/2,?_,(1-b)/2,?_,?_⟩
  · rw [abs_lt] at ha
    constructor <;> linarith only [ha.1,ha.2]
  · rw [abs_lt] at hb
    constructor <;> linarith only [hb.1,hb.2]
  linear_combination (norm := module) (1/2:ℝ) • h

omit flat ac bd in
private theorem offset_budget :
    |⟪A-C,A+C-(B+D)⟫_ℝ| + |⟪B-D,A+C-(B+D)⟫_ℝ| ≤
      ‖A-B‖^2 + ‖B-C‖^2 + ‖C-D‖^2 + ‖D-A‖^2 - 4*l := by
  obtain ⟨_,_,_,_,plus,minus⟩ := diagonal_dots A B C D
  apply sum_abs
  · rw [plus,abs_le]
    constructor <;> linarith only [ab.1,bc.1,cd.1,da.1]
  rw [minus,abs_le]
  constructor <;> linarith only [ab.1,bc.1,cd.1,da.1]

theorem band : 4*l ≤ ‖A-C‖^2 + ‖B-D‖^2 := by
  obtain ⟨a,b,ha,hb,h⟩ := frame flat ac bd ab bc cd da
  have budget := offset_budget ab bc cd da
  linarith only [diagonal_sum A B C D,(offset_le ha hb h).trans budget]

theorem large_diagonal : 2*l ≤ ‖A-C‖^2 ∨ 2*l ≤ ‖B-D‖^2 := by
  by_cases h : 2*l ≤ ‖A-C‖^2
  · exact Or.inl h
  exact Or.inr (by linarith only [h,band flat ac bd ab bc cd da])

end Band

theorem equal (flat : det (B-A) (C-A) (D-A) = 0)
    (ac : A ≠ C) (bd : B ≠ D)
    (ab : ‖A-B‖^2 = l) (bc : ‖B-C‖^2 = l)
    (cd : ‖C-D‖^2 = l) (da : ‖D-A‖^2 = l) :
    B+D = A+C ∧ ‖A-C‖^2 + ‖B-D‖^2 = 4*l := by
  have ha : l-l < ‖A-C‖^2 := by
    rw [sub_self]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ac))
  have hb : l-l < ‖B-D‖^2 := by
    rw [sub_self]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr bd))
  have bound := band flat ha hb ⟨ab.ge,ab.le⟩ ⟨bc.ge,bc.le⟩ ⟨cd.ge,cd.le⟩ ⟨da.ge,da.le⟩
  have E := diagonal_sum A B C D
  rw [ab,bc,cd,da] at E
  have hw : ‖A+C-(B+D)‖^2 = 0 := by linarith only [E,bound,sq_nonneg ‖A+C-(B+D)‖]
  exact ⟨(sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw))).symm,
    by linarith only [E,hw]⟩

assert_kernel_only crossing
assert_kernel_only band
assert_kernel_only large_diagonal
assert_kernel_only equal

end TetraStereo.Combinatorics.Universal.FlipPlane
