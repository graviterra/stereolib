import TetraStereo.Combinatorics.UniversalSpinMirrorGeometry
import Mathlib.Topology.Order.IntermediateValue

/-!
# Recovering the hidden branch from a single tetrahedron

The top energy in the six-row table supplies the even part of the
squared volume. Subtracting it leaves exactly the signed cube of the
parameter, up to a fixed scale. Only one realization is needed.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.MirrorVolume
open Universal.Flip UniversalStereo.Shape MirrorSectors MirrorSectors.Sector

def peak (t : ℝ) := energy t c2

theorem peak_strict (t : ℝ) (s : Sector) (h : s ≠ c2) :
    energy t s < peak t := by
  cases s <;> simp only [peak, energy, row, A, B, C] at *
  all_goals first | contradiction | linarith [sq_nonneg (t+1/12), sq_nonneg (t-1/12)]

/-- The largest energy has the same ambiguity as the whole unweighted spectrum. -/
theorem peak_iff (t u : ℝ) : peak t = peak u ↔ t = u ∨ t = -u := by
  simp only [peak, energy, row, C]
  rw [← sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> intro <;> linarith

def baseline (e : ℝ) : ℝ :=
  let m := (4*e - 21) / 9
  let a := 3*m + 1
  (18*(a^2 - m) - a^3 + 3*a*m/4) / 144

/-- Here v is the ordinary tetrahedral volume squared. -/
def score (e v : ℝ) := 576 * (v - baseline e)

theorem single_cube (t : ℝ) : score (peak t) (volume t) = t^3 := by
  simp only [score, baseline, peak, energy, row, C, volume, volumeSq, areaSq, side, base, mean]
  ring

theorem pose_cube {t : ℝ} {p : Pose} (hp : lengths p = shape t) :
    score (peak t) (poseVolumeSq p) = t^3 := by
  rw [pose_volume hp]
  exact single_cube t

theorem recover {t u : ℝ} {p q : Pose} (hp : lengths p = shape t)
    (hq : lengths q = shape u) :
    (peak t, poseVolumeSq p) = (peak u, poseVolumeSq q) ↔ t = u := by
  constructor
  · intro h
    have eq := congrArg (fun x : ℝ × ℝ => score x.1 x.2) h
    change score (peak t) (poseVolumeSq p) = score (peak u) (poseVolumeSq q) at eq
    rw [pose_cube hp, pose_cube hq] at eq
    exact (Odd.strictMono_pow (show Odd 3 from ⟨1, rfl⟩)).injective eq
  · rintro rfl
    rw [pose_volume hp, pose_volume hq]

/-- A test on two real numbers. Both labels survive at each crossing. -/
def predicts (e v : ℝ) (s : Sector) : Prop :=
  (s = a0 ∧ score e v ≤ -1/8) ∨
  (s = b0 ∧ 1/8 ≤ score e v) ∨
  (s = c1 ∧ -1/8 ≤ score e v ∧ score e v ≤ 1/8)

theorem phase {t : ℝ} {p : Pose} (hp : lengths p = shape t) (s : Sector) :
    Ground t s ↔ predicts (peak t) (poseVolumeSq p) s := by
  rw [ground_by_volume, predicts, pose_cube hp, cubic]
  refine or_congr (and_congr_right fun _ => ?_)
    (or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => and_congr ?_ ?_))
  all_goals constructor <;> intro h <;> linarith

/-- The same scalar reading occurs at two actual noncoplanar realizations
whose unique minimizing rows have opposite singlet parities. -/
def ambiguous (f : ℝ → Pose → ℝ) : Prop :=
  ∃ t u : ℝ, ∃ p q : Pose, |t| ≤ 1 ∧ |u| ≤ 1 ∧
    lengths p = shape t ∧ lengths q = shape u ∧ orient p ≠ 0 ∧ orient q ≠ 0 ∧
    f t p = f u q ∧ (∀ s, Ground t s ↔ s = a0) ∧ (∀ s, Ground u s ↔ s = b0)

private theorem pair (f : ℝ → Pose → ℝ) (u : ℝ) (hu : u ∈ Set.Icc (2/3 : ℝ) (3/4))
    (he : ∀ p q, lengths p = shape (-3/4) → lengths q = shape u → f (-3/4) p = f u q) :
    ambiguous f := by
  have ht : |(-3/4 : ℝ)| ≤ 1 := by norm_num
  have h : |u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1,hu.2]
  obtain ⟨p,hp,ip⟩ := family_exists (-3/4) ht
  obtain ⟨q,hq,iq⟩ := family_exists u h
  refine ⟨_,_,p,q,ht,h,hp,hq,ip,iq,he p q hp hq,?_,?_⟩
  · intro s
    rw [ground_iff]
    norm_num
  · intro s
    have hi : 1/2 < u := by linarith [hu.1]
    have lo : -1/2 < u := by linarith
    simp only [ground_iff, not_le_of_gt hi, not_le_of_gt lo, le_of_lt hi,
      and_false, and_true, or_false, false_or]

theorem peak_ambiguous : ambiguous (fun t _ => peak t) := by
  refine pair _ (3/4) (by constructor <;> norm_num) (fun _ _ _ _ => ?_)
  exact (peak_iff _ _).mpr (Or.inr (by ring))

theorem volume_ambiguous : ambiguous (fun _ p => poseVolumeSq p) := by
  have continuous : Continuous volume := by
    unfold volume volumeSq areaSq side base mean
    fun_prop
  have between : volume (-3/4) ∈ Set.Icc (volume (2/3)) (volume (3/4)) := by
    constructor <;> norm_num [volume, volumeSq, areaSq, side, base, mean]
  obtain ⟨u,hu,hv⟩ := intermediate_value_Icc (by norm_num : (2/3 : ℝ) ≤ 3/4)
    continuous.continuousOn between
  apply pair _ u hu
  intro p q hp hq
  rw [pose_volume hp, pose_volume hq]
  exact hv.symm

assert_kernel_only peak_ambiguous
assert_kernel_only volume_ambiguous
assert_kernel_only peak_strict
assert_kernel_only peak_iff
assert_kernel_only single_cube
assert_kernel_only pose_cube
assert_kernel_only recover
assert_kernel_only phase

end TetraStereo.Combinatorics.SpinReturn.MirrorVolume
