import TetraStereo.Combinatorics.UniversalHingeSpatial

/-!
# A three-anchor frame with a signed normal component

Translate the first anchor to the origin. Subtracting sphere equations
gives the two inner products of the unknown displacement against u and v.
The normal component of the trial displacement selects a side of the plane.
-/

namespace TetraStereo.Combinatorics.Universal.Packing.Tri
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def moment (r s : ℝ) (u : V) : ℝ := (r + ‖u‖^2 - s) / 2

def foot (r s t : ℝ) (u v : V) : V :=
  (‖cp u v‖^2)⁻¹ • cp (cp u v) (moment r t v • u - moment r s u • v)

def offset (f u v : V) : V :=
  (‖cp u v‖^2)⁻¹ • (⟪cp u v,f⟫_ℝ • cp u v)

variable {r s t : ℝ} {f u v : V}

private theorem mixed (u v n : V) (k l : ℝ) :
    ⟪cp n (l • u - k • v),u⟫_ℝ = k * det n u v ∧
    ⟪cp n (l • u - k • v),v⟫_ℝ = l * det n u v := by
  rw [Hinge.normal_dot,Hinge.normal_dot]
  simp only [det,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  constructor <;> ring

theorem foot_moments (r s t : ℝ) (nz : cp u v ≠ 0) :
    ⟪foot r s t u v,u⟫_ℝ = moment r s u ∧
    ⟪foot r s t u v,v⟫_ℝ = moment r t v := by
  obtain ⟨p,q⟩ := mixed u v (cp u v) (moment r s u) (moment r t v)
  have ne : ‖cp u v‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr nz)
  unfold foot
  rw [real_inner_smul_left,real_inner_smul_left,p,q,← Hinge.normal_dot,
    real_inner_self_eq_norm_sq]
  constructor <;> rw [← mul_assoc,mul_comm _ (moment _ _ _),mul_assoc,inv_mul_cancel₀ ne,mul_one]

theorem orthogonal (r s t : ℝ) (f u v : V) :
    ⟪foot r s t u v,offset f u v⟫_ℝ = 0 := by
  unfold foot offset
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,Hinge.normal_left]
  simp

theorem regular (h : det f u v ≠ 0) : cp u v ≠ 0 ∧ offset f u v ≠ 0 := by
  rw [← Hinge.normal_dot] at h
  have nz : cp u v ≠ 0 := by
    intro e
    rw [e,inner_zero_left] at h
    exact h rfl
  exact ⟨nz,smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz)))
    (smul_ne_zero h nz)⟩

private theorem moment_read (hr : ‖f‖^2 = r) (hs : ‖f-u‖^2 = s) :
    moment r s u = ⟪f,u⟫_ℝ := by
  rw [norm_sub_sq_real] at hs
  unfold moment
  linarith

theorem split_at (hr : ‖f‖^2 = r) (hs : ‖f-u‖^2 = s) (ht : ‖f-v‖^2 = t)
    (nz : cp u v ≠ 0) :
    foot r s t u v + offset f u v = f := by
  unfold foot offset
  rw [moment_read hr hs,moment_read hr ht,← triple_cp,triple_cp (cp u v) f (cp u v),
    real_inner_self_eq_norm_sq,← smul_add,sub_add_cancel,
    inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))]

theorem height_at (hr : ‖f‖^2 = r) (hs : ‖f-u‖^2 = s) (ht : ‖f-v‖^2 = t)
    (nz : cp u v ≠ 0) :
    r - ‖foot r s t u v‖^2 = ‖offset f u v‖^2 := by
  have e : ‖foot r s t u v + offset f u v‖^2 = r := by
    rw [split_at hr hs ht nz,hr]
  rw [norm_add_sq_real,orthogonal] at e
  linarith

assert_kernel_only foot_moments
assert_kernel_only orthogonal
assert_kernel_only regular
assert_kernel_only split_at
assert_kernel_only height_at

end
end TetraStereo.Combinatorics.Universal.Packing.Tri
