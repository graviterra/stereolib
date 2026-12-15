import TetraStereo.Combinatorics.UniversalFlipPlane

/-!
# Exact excess in the diagonal bound

Place masses 1−s,s at A,C and 1−t,t at B,D. The weighted sum of
cross distances squared is the sum of the two variances and the
squared distance between the centres. At a diagonal intersection
the last term vanishes. After rescaling, the excess of the squared
diagonal sum above 4l splits into six nonnegative terms.
-/

namespace TetraStereo.Combinatorics.Universal.FlipPlane

open Set HexagonStrip
open scoped InnerProductSpace

section AnyDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B C D : E} {l s t : ℝ}

set_option maxHeartbeats 600000 in
theorem excess (A B C D : E) (l s t : ℝ) :
    ‖A-C‖^2 + ‖B-D‖^2 - 4*l + 4*‖(A+s • (C-A))-(B+t • (D-B))‖^2 =
      (2*s-1)^2 * ‖A-C‖^2 + (2*t-1)^2 * ‖B-D‖^2 +
      4*((1-s)*(1-t)*(‖A-B‖^2-l) + s*(1-t)*(‖B-C‖^2-l) +
          s*t*(‖C-D‖^2-l) + (1-s)*t*(‖D-A‖^2-l)) := by
  rw [show A+s • (C-A) = (1-s) • A + s • C by module,
    show B+t • (D-B) = (1-t) • B + t • D by module]
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_comm A D,real_inner_comm B C]
  ring

variable (meet : A+s • (C-A) = B+t • (D-B))
  (ab : l ≤ ‖A-B‖^2) (bc : l ≤ ‖B-C‖^2)
  (cd : l ≤ ‖C-D‖^2) (da : l ≤ ‖D-A‖^2)

include meet ab bc cd da

theorem crossing_bound (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    4*l + (2*s-1)^2 * ‖A-C‖^2 + (2*t-1)^2 * ‖B-D‖^2 ≤ ‖A-C‖^2 + ‖B-D‖^2 := by
  have h := excess A B C D l s t
  rw [meet,sub_self,norm_zero] at h
  have a := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr ab)
  have b := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr bc)
  have c := mul_nonneg (mul_nonneg hs.1 ht.1) (sub_nonneg.mpr cd)
  have d := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ht.1) (sub_nonneg.mpr da)
  linarith only [h,a,b,c,d]

theorem crossing_rigid (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (sharp : ‖A-C‖^2 + ‖B-D‖^2 = 4*l) :
    ‖A-B‖^2 = l ∧ ‖B-C‖^2 = l ∧ ‖C-D‖^2 = l ∧ ‖D-A‖^2 = l := by
  have h := excess A B C D l s t
  rw [meet,sub_self,norm_zero,sharp] at h
  have a := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr ht.2)
  have b := mul_pos hs.1 (sub_pos.mpr ht.2)
  have c := mul_pos hs.1 ht.1
  have d := mul_pos (sub_pos.mpr hs.2) ht.1
  have e := mul_nonneg a.le (sub_nonneg.mpr ab)
  have f := mul_nonneg b.le (sub_nonneg.mpr bc)
  have g := mul_nonneg c.le (sub_nonneg.mpr cd)
  have j := mul_nonneg d.le (sub_nonneg.mpr da)
  have k := mul_nonneg (sq_nonneg (2*s-1)) (sq_nonneg ‖A-C‖)
  have m := mul_nonneg (sq_nonneg (2*t-1)) (sq_nonneg ‖B-D‖)
  refine ⟨le_antisymm ?_ ab,le_antisymm ?_ bc,le_antisymm ?_ cd,le_antisymm ?_ da⟩
  · by_contra! lt
    linarith only [h,mul_pos a (sub_pos.mpr lt),f,g,j,k,m]
  · by_contra! lt
    linarith only [h,e,mul_pos b (sub_pos.mpr lt),g,j,k,m]
  · by_contra! lt
    linarith only [h,e,f,mul_pos c (sub_pos.mpr lt),j,k,m]
  by_contra! lt
  linarith only [h,e,f,g,mul_pos d (sub_pos.mpr lt),k,m]

end AnyDimension

theorem band_sharp_iff {A B C D : V} {l L : ℝ}
    (flat : det (B-A) (C-A) (D-A) = 0)
    (ac : L-l < ‖A-C‖^2) (bd : L-l < ‖B-D‖^2)
    (ab : ‖A-B‖^2 ∈ Icc l L) (bc : ‖B-C‖^2 ∈ Icc l L)
    (cd : ‖C-D‖^2 ∈ Icc l L) (da : ‖D-A‖^2 ∈ Icc l L) :
    ‖A-C‖^2 + ‖B-D‖^2 = 4*l ↔
      ‖A-B‖^2 = l ∧ ‖B-C‖^2 = l ∧ ‖C-D‖^2 = l ∧ ‖D-A‖^2 = l := by
  obtain ⟨s,hs,t,ht,meet⟩ := crossing flat ac bd ab bc cd da
  refine ⟨crossing_rigid meet ab.1 bc.1 cd.1 da.1 hs ht,?_⟩
  rintro ⟨e,f,g,h⟩
  exact le_antisymm (by linarith only [diagonal_sum A B C D,e,f,g,h,sq_nonneg ‖A+C-(B+D)‖])
    (band flat ac bd ab bc cd da)

assert_kernel_only excess
assert_kernel_only crossing_bound
assert_kernel_only crossing_rigid
assert_kernel_only band_sharp_iff

end TetraStereo.Combinatorics.Universal.FlipPlane
