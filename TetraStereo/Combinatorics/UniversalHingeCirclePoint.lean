import TetraStereo.Combinatorics.UniversalHingeCircleFrame

/-! # Spatial candidates for a strict triangle

Fix two sites and two positive lengths. The strict triangle inequalities
give a positive radius. A rational parametrization of the unit circle
then places the remaining site with both prescribed lengths. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def fraction (a b : V) (r s : ℝ) := (r^2+‖b-a‖^2-s^2) / (2*‖b-a‖^2)

def center (a b : V) (r s : ℝ) := a + fraction a b r s • (b-a)

def height (a b : V) (r s : ℝ) :=
  Real.sqrt (r^2 - (fraction a b r s)^2 * ‖b-a‖^2)

def admissiblePlane (a b : V) (r s : ℝ) (q : V × V) :=
  q.1 ≠ 0 ∧ (⟪q.1,center a b r s-q.2⟫_ℝ ≠ 0 ∨ ¬ ∃ u : ℝ, q.1 = u • (b-a))

variable {a b : V} {r s : ℝ}

theorem height_spec (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s) :
    0 < height a b r s ∧
      (fraction a b r s)^2 * ‖b-a‖^2 + (height a b r s)^2 = r^2 ∧
      (fraction a b r s-1)^2 * ‖b-a‖^2 + (height a b r s)^2 = s^2 := by
  rw [norm_sub_rev a b] at h1 h2 h3
  have dn : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ab.symm)
  let t := fraction a b r s
  have eq : 2 * ‖b-a‖^2 * t = r^2+‖b-a‖^2-s^2 := by
    unfold t fraction
    field_simp
  have pos : 0 < r^2 - t^2 * ‖b-a‖^2 := by
    have heron :
        4 * ‖b-a‖^2 * (r^2 - t^2 * ‖b-a‖^2) =
        (s+‖b-a‖-r)*(r+‖b-a‖-s)*(r+s-‖b-a‖)*(r+s+‖b-a‖) := by
      linear_combination -(2 * ‖b-a‖^2 * t + (r^2+‖b-a‖^2-s^2)) * eq
    apply pos_of_mul_pos_right _ (show 0 ≤ 4 * ‖b-a‖^2 by positivity)
    rw [heron]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) (sub_pos.mpr h3))
      (add_pos (add_pos hr hs) dn)
  have hh : (height a b r s)^2 = r^2 - t^2 * ‖b-a‖^2 := Real.sq_sqrt pos.le
  change 0 < height a b r s ∧ t^2 * _ + _ = r^2 ∧ (t-1)^2 * _ + _ = s^2
  refine ⟨Real.sqrt_pos.mpr pos,?_,?_⟩
  · rw [hh]
    ring
  rw [hh]
  linear_combination -eq

namespace CircleFrame
variable {d : V}

def turn (F : CircleFrame d) (t : ℝ) :=
  ((1-t^2)/(1+t^2)) • F.u + (2*t/(1+t^2)) • F.v

theorem turn_unit (F : CircleFrame d) (t : ℝ) : ‖F.turn t‖^2 = 1 := by
  have den : 0 < 1+t^2 := by positivity
  rw [turn,norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,F.u_unit,F.v_unit,
    real_inner_smul_left,real_inner_smul_right,F.uv]
  field_simp
  ring

theorem turn_sq (F : CircleFrame d) (t k h : ℝ) :
    ‖k • d + h • F.turn t‖^2 = k^2 * ‖d‖^2 + h^2 := by
  have orth : ⟪d,F.turn t⟫_ℝ = 0 := by
    rw [turn,inner_add_right,real_inner_smul_right,real_inner_smul_right,F.du,F.dv]
    ring
  rw [norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs,turn_unit,
    real_inner_smul_left,real_inner_smul_right,orth]
  ring
end CircleFrame

def circlePoint (a b : V) (r s : ℝ) (F : CircleFrame (b-a)) (t : ℝ) :=
  center a b r s + height a b r s • F.turn t

theorem circlePoint_spec (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    (F : CircleFrame (b-a)) (t : ℝ) :
    ‖circlePoint a b r s F t-a‖ = r ∧ ‖circlePoint a b r s F t-b‖ = s := by
  obtain ⟨_,u,v⟩ := height_spec hr hs ab h1 h2 h3
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [show circlePoint a b r s F t-a =
      fraction a b r s • (b-a) + height a b r s • F.turn t from by
        unfold circlePoint center; module,F.turn_sq,u]
  apply (sq_eq_sq₀ (norm_nonneg _) hs.le).mp
  rw [show circlePoint a b r s F t-b =
      (fraction a b r s-1) • (b-a) + height a b r s • F.turn t from by
        unfold circlePoint center; module,F.turn_sq,v]

assert_kernel_only height_spec
assert_kernel_only CircleFrame.turn_unit
assert_kernel_only CircleFrame.turn_sq
assert_kernel_only circlePoint_spec
end
end TetraStereo.Combinatorics.Universal.Hinge
