import TetraStereo.Combinatorics.UniversalFlipPlaneEmbeddedSharp

/-!
# Long-diagonal regime for the sharp opposite-edge distance

For diagonal lower bound d above L+l the short-diagonal estimate only
yields l. Here the complementary bound (d-L)²/L follows from an inner
product with a vector interpolated between the other two edges. This
second estimate uses only the four edge upper bounds.
-/

namespace TetraStereo.Combinatorics.Universal.FlipPlane

open HexagonStrip Set
open scoped InnerProductSpace
noncomputable section

variable {A B C D : V} {s t l L d : ℝ}

/-- The vector paired with the point difference interpolates between
A-D and B-C. The squared remainder has nonnegative coefficient. -/
private theorem long_identity (A B C D : V) (s t : ℝ) :
    let x := 1-s-t
    let y := t-s
    4 * ⟪A+s • (B-A)-(C+t • (D-C)),
          ((1-y)/2) • (A-D) + ((1+y)/2) • (B-C)⟫_ℝ =
      (2+x)*‖A-C‖^2 + (2-x)*‖B-D‖^2 - (2+x*y)*‖A-B‖^2 - (2-x*y)*‖C-D‖^2 +
        (1-y^2)*‖A-D-(B-C)‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_add_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm A B,
    real_inner_comm A C,real_inner_comm A D,real_inner_comm B C,
    real_inner_comm B D,real_inner_comm C D]
  ring

private theorem long_norm {P Q : V} {y : ℝ} (hy : |y| ≤ 1)
    (hp : ‖P‖^2 ≤ L) (hq : ‖Q‖^2 ≤ L) :
    ‖((1-y)/2) • P + ((1+y)/2) • Q‖^2 ≤ L := by
  have a : 0 ≤ (1-y)/2 := by linarith only [(abs_le.mp hy).2]
  have b : 0 ≤ (1+y)/2 := by linarith only [(abs_le.mp hy).1]
  have hL := (sq_nonneg _).trans hp
  apply Real.le_sqrt_of_sq_le at hp
  apply Real.le_sqrt_of_sq_le at hq
  apply (Real.le_sqrt (norm_nonneg _) hL).mp
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg a,abs_of_nonneg b]
  linarith only [mul_le_mul_of_nonneg_left hp a,mul_le_mul_of_nonneg_left hq b]

/-- If both squared diagonals are at least d ≥ L, every pair of
points on opposite edges has squared separation at least (d-L)²/L. -/
theorem clearance_long
    (ab : ‖A-B‖^2 ≤ L) (bc : ‖B-C‖^2 ≤ L)
    (cd : ‖C-D‖^2 ≤ L) (da : ‖D-A‖^2 ≤ L)
    (ac : d ≤ ‖A-C‖^2) (bd : d ≤ ‖B-D‖^2)
    (hL : 0 < L) (hd : L ≤ d)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (d-L)^2/L ≤ ‖A+s • (B-A)-(C+t • (D-C))‖^2 := by
  let x := 1-s-t
  let y := t-s
  have hx : |x| ≤ 1 := by
    unfold x
    rw [abs_le]
    constructor <;> linarith only [hs.1,hs.2,ht.1,ht.2]
  have hy : |y| ≤ 1 := by
    unfold y
    rw [abs_le]
    constructor <;> linarith only [hs.1,hs.2,ht.1,ht.2]
  have hxy : |x*y| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hx (abs_nonneg _) hy
  have pos {z : ℝ} (h : |z| ≤ 1) : 0 ≤ 2+z ∧ 0 ≤ 2-z := by
    rw [abs_le] at h
    constructor <;> linarith only [h.1,h.2]
  let X := A+s • (B-A)-(C+t • (D-C))
  let Y := ((1-y)/2) • (A-D) + ((1+y)/2) • (B-C)
  have rest : 0 ≤ 1-y^2 := by nlinarith only [abs_le.mp hy]
  have dot : d-L ≤ ⟪X,Y⟫_ℝ := by
    have id := long_identity A B C D s t
    change 4 * ⟪X,Y⟫_ℝ = (2+x)*‖A-C‖^2 + (2-x)*‖B-D‖^2 -
      (2+x*y)*‖A-B‖^2 - (2-x*y)*‖C-D‖^2 + (1-y^2)*‖A-D-(B-C)‖^2 at id
    linarith only [id,mul_le_mul_of_nonneg_left ac (pos hx).1,
      mul_le_mul_of_nonneg_left bd (pos hx).2,mul_le_mul_of_nonneg_left ab (pos hxy).1,
      mul_le_mul_of_nonneg_left cd (pos hxy).2,mul_nonneg rest (sq_nonneg ‖A-D-(B-C)‖)]
  rw [norm_sub_rev] at da
  have cap : ‖Y‖^2 ≤ L := long_norm hy da bc
  have sq := (sq_le_sq₀ (sub_nonneg.mpr hd) (mul_nonneg (norm_nonneg X) (norm_nonneg Y))).mpr
    (dot.trans (real_inner_le_norm X Y))
  rw [mul_pow] at sq
  exact (div_le_iff₀ hL).mpr (sq.trans (mul_le_mul_of_nonneg_left cap (sq_nonneg _)))

assert_kernel_only clearance_long

end
end TetraStereo.Combinatorics.Universal.FlipPlane
