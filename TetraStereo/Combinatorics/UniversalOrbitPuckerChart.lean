import TetraStereo.Combinatorics.UniversalOrbitPucker

/-! # A global chart for the short closing edge -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
noncomputable section
open Set

abbrev Frame := Ray × Ray
def unitPair (p : Ray) := p.1^2 + p.2^2 = 1
def spanSq (p : Frame) := (1-p.1.1)^2 + (1-p.2.1)^2 + (p.2.2-p.1.2)^2
def level (k : ℝ) := {p : Frame | unitPair p.1 ∧ unitPair p.2 ∧ spanSq p = k}

def arm (u : ℝ) : Ray := ((1-u^2)/(1+u^2),2*u/(1+u^2))
def half (v : Ray) : ℝ := v.2/(1+v.1)
def hinge (p : Ray) : Frame := (arm p.1,arm p.2)
def slopes (q : Frame) : Ray := (half q.1,half q.2)

theorem arm_unit (u : ℝ) : unitPair (arm u) := by
  simp only [unitPair,arm]
  field_simp
  ring

theorem half_arm (u : ℝ) : half (arm u) = u := by
  have e : 1 + (1-u^2)/(1+u^2) = 2/(1+u^2) := by field_simp; ring
  simp only [half,arm,e]
  field_simp

theorem arm_half {v : Ray} (h : unitPair v) (hn : 1 + v.1 ≠ 0) :
    arm (half v) = v := by
  have d : 0 < 1 + half v ^ 2 := by positivity
  have a : (1+v.1)^2 + v.2^2 = 2*(1+v.1) := by unfold unitPair at h; linarith
  apply Prod.ext
  · change (1-half v ^ 2)/(1+half v ^ 2) = v.1
    rw [div_eq_iff d.ne']
    unfold half
    field_simp
    linear_combination -(1+v.1)*a
  change 2*half v/(1+half v ^ 2) = v.2
  rw [div_eq_iff d.ne']
  unfold half
  field_simp
  linear_combination -v.2*a

theorem hinge_iff (k : ℝ) (p : Ray) : hinge p ∈ level k ↔ p ∈ curve k := by
  have a := arm_unit p.1
  have b := arm_unit p.2
  have eq : spanSq (hinge p) = 4 - 2 * ((arm p.1).1 + (arm p.2).1 +
      (arm p.1).2*(arm p.2).2) := by
    simp only [spanSq,hinge]
    unfold unitPair at a b
    linarith only [a,b]
  rw [level,mem_setOf,eq]
  simp only [hinge,arm_unit,true_and]
  simp only [arm,curve,mem_setOf,quart,quad]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem slopes_hinge (p : Ray) : slopes (hinge p) = p := by simp [slopes,hinge,half_arm]

variable {k : ℝ} {q : Frame}
theorem chart_regular (hi : k < 4) (h : q ∈ level k) :
    1+q.1.1 ≠ 0 ∧ 1+q.2.1 ≠ 0 := by
  have he := h.2.2
  unfold spanSq at he
  constructor <;> intro e <;>
    nlinarith [sq_nonneg (q.2.2-q.1.2),sq_nonneg (1-q.2.1),sq_nonneg (1-q.1.1)]

theorem hinge_slopes (hi : k < 4) (h : q ∈ level k) : hinge (slopes q) = q :=
  Prod.ext (arm_half h.1 (chart_regular hi h).1) (arm_half h.2.1 (chart_regular hi h).2)

theorem continuous_hinge : Continuous hinge := by
  have ha : Continuous arm := by
    unfold arm
    exact Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop) (by intro x; positivity))
      (Continuous.div (by fun_prop) (by fun_prop) (by intro x; positivity))
  unfold hinge
  fun_prop

def chart (hi : k < 4) : curve k ≃ₜ level k where
  toFun p := ⟨hinge p,(hinge_iff _ _).mpr p.property⟩
  invFun q := ⟨slopes q,(hinge_iff _ _).mp (by rw [hinge_slopes hi q.property]; exact q.property)⟩
  left_inv p := Subtype.ext (slopes_hinge _)
  right_inv q := Subtype.ext (hinge_slopes hi q.property)
  continuous_toFun := (continuous_hinge.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    unfold slopes half
    exact Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop)
      (fun q => (chart_regular hi q.property).1))
      (Continuous.div (by fun_prop) (by fun_prop) (fun q => (chart_regular hi q.property).2))

assert_kernel_only arm_unit
assert_kernel_only half_arm
assert_kernel_only arm_half
assert_kernel_only hinge_iff
assert_kernel_only slopes_hinge
assert_kernel_only chart_regular
assert_kernel_only hinge_slopes
assert_kernel_only continuous_hinge
assert_kernel_only chart
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
