import TetraStereo.Combinatorics.UniversalSpinMirrorReadout

/-!
# The exact two-measurement image of the spatial mirror family

After a triangular polynomial change of readings the image is the
bounded semicubical parabola. The tests use only arithmetic and order.
The parameter formula is total, including at the singular point.
-/
namespace TetraStereo.Combinatorics.SpinReturn.MirrorVolume
open Universal.Flip UniversalStereo.Shape MirrorSectors MirrorSectors.Sector

noncomputable section

def mag (e : ℝ) := (4*e - 21) / 9

theorem mag_peak (t : ℝ) : mag (peak t) = t^2 := by
  simp only [mag, peak, energy, row, C]
  ring

def Valid (e v : ℝ) := 0 ≤ mag e ∧ mag e ≤ 1 ∧ (score e v)^2 = (mag e)^3

def Realizes (t e v : ℝ) : Prop :=
  |t| ≤ 1 ∧ peak t = e ∧
    ∃ p : Pose, lengths p = shape t ∧ orient p ≠ 0 ∧ poseVolumeSq p = v

def parameter (e v : ℝ) := if mag e = 0 then 0 else score e v / mag e

private theorem bounds (t : ℝ) : |t| ≤ 1 ↔ t^2 ≤ 1 := by
  simpa only [abs_one, one_pow] using (sq_le_sq (a := t) (b := (1 : ℝ))).symm

theorem realizes_iff (t e v : ℝ) :
    Realizes t e v ↔ |t| ≤ 1 ∧ mag e = t^2 ∧ score e v = t^3 := by
  constructor
  · rintro ⟨ht,rfl,p,hp,_,rfl⟩
    exact ⟨ht,mag_peak t,pose_cube hp⟩
  · rintro ⟨ht,hm,hc⟩
    have he : peak t = e := by
      have h := (mag_peak t).trans hm.symm
      unfold mag at h
      linarith
    obtain ⟨p,hp,np⟩ := family_exists t ht
    refine ⟨ht,he,p,hp,np,?_⟩
    have h := (pose_cube hp).trans hc.symm
    rw [he] at h
    unfold score at h
    linarith

private theorem cusp (m c : ℝ) (h : c^2 = m^3) :
    let t := if m = 0 then 0 else c/m
    m = t^2 ∧ c = t^3 := by
  by_cases z : m = 0
  · subst m
    simp at h
    simp [h]
  · simp only [if_neg z]
    have hm : (c/m)^2 = m := by
      rw [div_pow, h]
      field_simp
    exact ⟨hm.symm, by rw [pow_succ, hm, mul_div_cancel₀ _ z]⟩

/-- Exact feasibility and unique reconstruction on the entire closed interval. -/
theorem image_iff (t e v : ℝ) :
    Realizes t e v ↔ Valid e v ∧ parameter e v = t := by
  rw [realizes_iff, bounds]
  constructor
  · rintro ⟨ht,hm,hc⟩
    refine ⟨⟨hm.symm ▸ sq_nonneg t, by rw [hm]; exact ht, by rw [hm,hc]; ring⟩,?_⟩
    rw [parameter, hm, hc]
    by_cases h : t = 0
    · simp [h]
    · rw [if_neg (pow_ne_zero 2 h)]
      field_simp
  · rintro ⟨⟨_,hb,hc⟩,rfl⟩
    have h : mag e = (parameter e v)^2 ∧ score e v = (parameter e v)^3 :=
      cusp _ _ hc
    exact ⟨h.1.ge.trans hb,h⟩

theorem phase_iff (e v : ℝ) (s : Sector) :
    Valid e v ∧ predicts e v s ↔ ∃ t, Realizes t e v ∧ Ground t s := by
  constructor
  · rintro ⟨h,hs⟩
    have hr := (image_iff (parameter e v) e v).mpr ⟨h,rfl⟩
    refine ⟨_,hr,?_⟩
    obtain ⟨_,he,p,hp,_,hv⟩ := hr
    rwa [phase hp, he, hv]
  · rintro ⟨t,hr,hs⟩
    refine ⟨((image_iff _ _ _).mp hr).1,?_⟩
    obtain ⟨_,rfl,p,hp,_,rfl⟩ := hr
    exact (phase hp _).mp hs
end

assert_kernel_only mag_peak
assert_kernel_only realizes_iff
assert_kernel_only image_iff
assert_kernel_only phase_iff

end TetraStereo.Combinatorics.SpinReturn.MirrorVolume
