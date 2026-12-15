import TetraStereo.Combinatorics.UniversalOrbitPuckerChart

/-!
# The closing-edge level is a circle, with mirror acting antipodally

Use the unit sphere of the maximum norm on the parameter plane.
Only the positive rays matter. The long-edge levels come from an
involution on both arms which takes the squared closure k to 8 − k.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
noncomputable section
open Set

abbrev Rim := Metric.sphere (0 : Ray) 1

def direct (p : Ray) : Ray := ‖p‖⁻¹ • p
theorem rim_ne {p : Ray} (h : p ∈ Rim) : p ≠ 0 := by
  rintro rfl
  simp [Rim] at h

theorem direct_mem {p : Ray} (h : p ≠ 0) : direct p ∈ Rim := by
  rw [Rim,Metric.mem_sphere,dist_zero_right,direct,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem direct_smul (p : Ray) {r : ℝ} (hr : 0 < r) : direct (r • p) = direct p := by
  rw [direct,norm_smul,Real.norm_of_nonneg hr.le,mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ hr.ne',mul_one,direct]

variable {k : ℝ}

theorem stretch_direct (lo : 0 < k) (hi : k < 4) {p : Ray} (hp : p ∈ curve k) :
    stretch k (direct p) = p := by
  have hn := curve_ne lo hp
  have hd := rim_ne (direct_mem hn)
  have e := stretch_mem lo hi hd
  rw [stretch,direct,smul_smul] at e ⊢
  have a := unique_radius lo hi (mul_pos (factor_pos lo hi hd) (by positivity))
    zero_lt_one e (by simpa)
  rw [direct] at a
  rw [a,one_smul]

def radial (lo : 0 < k) (hi : k < 4) : Rim ≃ₜ curve k where
  toFun p := ⟨stretch k p,stretch_mem lo hi (rim_ne p.property)⟩
  invFun p := ⟨direct p,direct_mem (curve_ne lo p.property)⟩
  left_inv p := by
    apply Subtype.ext
    change direct (factor k p • p.val) = p.val
    rw [direct_smul _ (factor_pos lo hi (rim_ne p.property)),direct,
      (show ‖p.val‖ = 1 by simp [Rim]),inv_one,one_smul]
  right_inv p := Subtype.ext (stretch_direct lo hi p.property)
  continuous_toFun := (ContinuousOn.comp_continuous (stretch_cont lo hi)
    continuous_subtype_val (fun p => rim_ne p.property)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.norm.inv₀
      (fun p => norm_ne_zero_iff.mpr (curve_ne lo p.property))).smul continuous_subtype_val

def short (lo : 0 < k) (hi : k < 4) : Rim ≃ₜ level k := (radial lo hi).trans (chart hi)

def dual (p : Frame) : Frame := ((-p.1.1,-p.1.2),(-p.2.1,p.2.2))
def mirror (p : Frame) : Frame := ((p.1.1,-p.1.2),(p.2.1,-p.2.2))

theorem dual_mem {p : Frame} (h : p ∈ level k) : dual p ∈ level (8-k) := by
  refine ⟨by simpa [unitPair,dual] using h.1,by simpa [unitPair,dual] using h.2.1,?_⟩
  have a := h.1
  have b := h.2.1
  have c := h.2.2
  unfold unitPair at a b
  unfold spanSq at c
  simp only [spanSq,dual]
  linarith only [a,b,c]

def invert (k : ℝ) : level k ≃ₜ level (8-k) where
  toFun p := ⟨dual p,dual_mem p.property⟩
  invFun p := ⟨dual p,by simpa using dual_mem p.property⟩
  left_inv p := Subtype.ext (by simp [dual])
  right_inv p := Subtype.ext (by simp [dual])
  continuous_toFun := by apply Continuous.subtype_mk; unfold dual; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; unfold dual; fun_prop

def long (lo : 4 < k) (hi : k < 8) : Rim ≃ₜ level k :=
  (short (k := 8-k) (by linarith) (by linarith)).trans (invert k).symm

def opposite (p : Rim) : Rim := ⟨-p.val,by simp [Rim]⟩

theorem hinge_neg (p : Ray) : hinge (-p) = mirror (hinge p) := by
  simp [hinge,arm,mirror,neg_div]

theorem stretch_neg (k : ℝ) (p : Ray) : stretch k (-p) = -stretch k p := by
  have e : factor k (-p) = factor k p := by simp [factor,divisor,quart,quad]
  rw [stretch,stretch,e,smul_neg]

theorem short_mirror (lo : 0 < k) (hi : k < 4) (p : Rim) :
    (short lo hi (opposite p)).val = mirror (short lo hi p).val := by
  change hinge (stretch k (-p.val)) = mirror (hinge (stretch k p))
  rw [stretch_neg,hinge_neg]

theorem long_mirror (lo : 4 < k) (hi : k < 8) (p : Rim) :
    (long lo hi (opposite p)).val = mirror (long lo hi p).val := by
  change dual (hinge (stretch (8-k) (-p.val))) = mirror (dual (hinge (stretch (8-k) p)))
  rw [stretch_neg,hinge_neg]
  rfl

theorem rim_connected : IsPathConnected Rim := by
  apply isPathConnected_sphere _ _ zero_le_one
  rw [rank_prod',Module.rank_self]
  rw [one_add_one_eq_two]
  exact Cardinal.one_lt_two

assert_kernel_only rim_ne
assert_kernel_only direct_mem
assert_kernel_only direct_smul
assert_kernel_only stretch_direct
assert_kernel_only radial
assert_kernel_only short
assert_kernel_only dual_mem
assert_kernel_only invert
assert_kernel_only long
assert_kernel_only hinge_neg
assert_kernel_only stretch_neg
assert_kernel_only short_mirror
assert_kernel_only long_mirror
assert_kernel_only rim_connected
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
