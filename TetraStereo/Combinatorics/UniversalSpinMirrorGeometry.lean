import TetraStereo.Combinatorics.UniversalSpinMirrorVolume
import TetraStereo.Combinatorics.UniversalFlipBridge
import TetraStereo.Combinatorics.UniversalFlipLiftRealize
import TetraStereo.Combinatorics.UniversalFlipMinor

/-!
# Euclidean realizations of the four-site mirror family

Anchor the Gram matrix at the first base vertex. The two leading minors
and the determinant certify when a noncoplanar realization exists. This
geometric certificate does not assume a physical law relating distances
to the six scalar sectors used for the spectral comparison.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.MirrorVolume
open Universal.Flip UniversalStereo.Shape MirrorSectors

def tetra (u v w r : ℝ) : Table :=
  ![![0,u,v,r], ![u,0,w,r], ![v,w,0,r], ![r,r,r,0]]

private theorem clean (u v w r : ℝ) : Clean (tetra u v w r) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  intro i
  fin_cases i <;> rfl

theorem gram_area (u v w r : ℝ) :
    let G := gramOf (tetra u v w r)
    G 0 0 * G 1 1 - G 0 1 ^ 2 = 4 * areaSq u v w := by
  simp [gramOf, tetra, areaSq]
  ring

theorem gram_volume (u v w r : ℝ) :
    (gramOf (tetra u v w r)).det = 36 * volumeSq u v w r := by
  simp [Matrix.det_fin_three, gramOf, tetra, volumeSq, areaSq]
  ring

/-- The orientation function is the signed triple product. -/
def poseVolumeSq (p : Pose) := (orient p / 6)^2

theorem pose_volume {p : Pose} {u v w r : ℝ} (h : lengths p = tetra u v w r) :
    poseVolumeSq p = volumeSq u v w r := by
  have d := gram_volume u v w r
  rw [← h] at d
  unfold lengths at d
  rw [gramOf_det] at d
  unfold poseVolumeSq orient
  linarith

def Spatial (u v w r : ℝ) : Prop :=
  ∃ p : Pose, lengths p = tetra u v w r ∧ orient p ≠ 0

theorem spatial_iff (u v w r : ℝ) :
    Spatial u v w r ↔ 0 < u ∧ 0 < areaSq u v w ∧ 0 < volumeSq u v w r := by
  have h := clean u v w r
  have p : Spatial u v w r ↔ (gramOf (tetra u v w r)).PosDef := by
    constructor
    · rintro ⟨p, hp, ho⟩
      rw [← pd_iff h, ← hp, lengths_pd]
      exact ho
    · intro hd
      obtain ⟨p, hp⟩ := realize_of_psd _ h.1 h.2 hd.posSemidef
      have eq : lengths p = tetra u v w r := funext fun i => funext (hp i)
      refine ⟨p, eq, ?_⟩
      rw [← lengths_pd, eq, pd_iff h]
      exact hd
  have d : gramOf (tetra u v w r) 0 0 = u := by simp [tetra, gramOf]
  have a := gram_area u v w r
  dsimp only at a
  rw [p, pos_iff _ (herm h), a, gram_volume, d]
  simp [mul_pos_iff_of_pos_left]

def shape (t : ℝ) := tetra (base t) (side t) (side t) 6

/-- Exact parameter test, without restricting to the sample interval. -/
theorem family_iff (t : ℝ) :
    Spatial (base t) (side t) (side t) 6 ↔ (side t)^2 < 6 * (4*side t - base t) := by
  have u : 0 < base t := by
    unfold base mean
    linarith [sq_nonneg (t-1/6)]
  have h : 0 < 4*side t - base t := by
    unfold base side mean
    linarith [sq_nonneg (t+1/6)]
  have a : 0 < areaSq (base t) (side t) (side t) := by
    unfold areaSq
    linarith [mul_pos u h]
  have v : volumeSq (base t) (side t) (side t) 6 =
      base t * (6 * (4*side t - base t) - (side t)^2) / 144 := by
    unfold volumeSq areaSq
    ring
  rw [spatial_iff, and_iff_right u, and_iff_right a, v, div_pos_iff_of_pos_right (by norm_num),
    mul_pos_iff_of_pos_left u, sub_pos]

theorem family_exists (t : ℝ) (ht : |t| ≤ 1) :
    ∃ p : Pose, lengths p = shape t ∧ orient p ≠ 0 := by
  apply (family_iff t).mpr
  obtain ⟨lo, hi⟩ := abs_le.mp ht
  have v : 0 < side t := by
    unfold side mean
    linarith [sq_nonneg (t+1/12)]
  have bound : side t < 12 := by
    unfold side mean
    linarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  have h : base t < 2*side t := by
    unfold base side mean
    linarith [sq_nonneg (t+1/3)]
  linarith [mul_lt_mul_of_pos_left bound v]

/-- For any two realizations, independent of their handedness. -/
theorem pose_difference {t : ℝ} {p q : Pose} (hp : lengths p = shape t)
    (hq : lengths q = shape (-t)) : poseVolumeSq p - poseVolumeSq q = t^3/288 := by
  rw [pose_volume hp, pose_volume hq]
  exact cubic t

theorem spatial_twist (t : ℝ) (ht : |t| ≤ 1) :
    ∃ p q : Pose, lengths p = shape t ∧ lengths q = shape (-t) ∧
      orient p ≠ 0 ∧ orient q ≠ 0 ∧
      (twisted t - twisted (-t))^3 = -497664 * (poseVolumeSq p - poseVolumeSq q) := by
  obtain ⟨p, hp, np⟩ := family_exists t ht
  obtain ⟨q, hq, nq⟩ := family_exists (-t) (by rwa [abs_neg])
  exact ⟨p, q, hp, hq, np, nq, by rw [pose_difference hp hq, twisted_cube, cubic]⟩

assert_kernel_only gram_area
assert_kernel_only gram_volume
assert_kernel_only pose_volume
assert_kernel_only spatial_iff
assert_kernel_only family_iff
assert_kernel_only family_exists
assert_kernel_only pose_difference
assert_kernel_only spatial_twist

end TetraStereo.Combinatorics.SpinReturn.MirrorVolume
