import TetraStereo.Combinatorics.UniversalChoiceReflectionPlane

/-!
# The other intersection of three spheres

Two distinct sites with equal distance rows to three anchors are
exchanged by reflection in their plane, when it exists uniquely.
The sum identity is division free and uses only squared distances.
Thus all coefficients of the affine update are rational whenever
the six prescribed squared distances are rational.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open HexagonStrip
open scoped InnerProductSpace

noncomputable section

variable {a b c x y : V}

def reflectionDot (a b c : V) :=
  (‖b-a‖^2 + ‖c-a‖^2 - ‖b-c‖^2)/2

def reflectionGram (a b c : V) :=
  ‖b-a‖^2 * ‖c-a‖^2 - reflectionDot a b c ^ 2

def reflectionWeight (a b c x : V) :=
  ‖c-a‖^2 * (‖b-a‖^2 + ‖x-a‖^2 - ‖x-b‖^2) -
    reflectionDot a b c * (‖c-a‖^2 + ‖x-a‖^2 - ‖x-c‖^2)

def reflected (a b c x : V) : V :=
  (2:ℝ) • a - x +
    (reflectionWeight a b c x / reflectionGram a b c) • (b-a) +
    (reflectionWeight a c b x / reflectionGram a b c) • (c-a)

theorem reflectionDot_eq (a b c : V) :
    reflectionDot a b c = ⟪b-a,c-a⟫_ℝ := by
  rw [reflectionDot,← sub_sub_sub_cancel_right b c a,norm_sub_sq_real (b-a) (c-a)]
  ring

private theorem projection (a b x : V) :
    ‖b-a‖^2 + ‖x-a‖^2 - ‖x-b‖^2 = 2*⟪b-a,x-a⟫_ℝ := by
  rw [norm_sub_rev x b,← sub_sub_sub_cancel_right b x a,norm_sub_sq_real (b-a) (x-a)]
  ring

private theorem same_projection (ha : ‖x-a‖^2 = ‖y-a‖^2)
    (hb : ‖x-b‖^2 = ‖y-b‖^2) :
    ⟪b-a,x-a⟫_ℝ = ⟪b-a,y-a⟫_ℝ := by
  have h := projection a b x
  rw [ha,hb,projection] at h
  linarith

private theorem perpendicular (ha : ‖x-a‖^2 = ‖y-a‖^2)
    (hb : ‖x-b‖^2 = ‖y-b‖^2) :
    ⟪b-a,x-y⟫_ℝ = 0 := by
  rw [← sub_sub_sub_cancel_right x y a,inner_sub_right,same_projection ha hb,sub_self]

private theorem bisector (ha : ‖x-a‖^2 = ‖y-a‖^2) :
    ⟪x + y - (2:ℝ) • a,x-y⟫_ℝ = 0 := by
  rw [show x + y - (2:ℝ) • a = (x-a) + (y-a) by module,
    ← sub_sub_sub_cancel_right x y a,inner_sub_right,inner_add_left,inner_add_left,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (x-a) (y-a),ha]
  ring

private theorem sum_projection (ha : ‖x-a‖^2 = ‖y-a‖^2)
    (hb : ‖x-b‖^2 = ‖y-b‖^2) :
    ⟪b-a,x + y - (2:ℝ) • a⟫_ℝ = 2 * ⟪b-a,x-a⟫_ℝ := by
  rw [show x + y - (2:ℝ) • a = (x-a) + (y-a) by module,inner_add_right,
    ← same_projection ha hb,two_mul]

/-- The midpoint is in the common anchor plane when the base is
noncollinear. No chirality choice remains after ruling out coincidence. -/
theorem reflection_sum (hxy : x ≠ y) (ha : ‖x-a‖^2 = ‖y-a‖^2)
    (hb : ‖x-b‖^2 = ‖y-b‖^2) (hc : ‖x-c‖^2 = ‖y-c‖^2) :
    reflectionGram a b c • (x + y - (2:ℝ) • a) =
      reflectionWeight a b c x • (b-a) + reflectionWeight a c b x • (c-a) := by
  have z := plane_sum (b-a) (c-a) _ (x-y) (sub_ne_zero.mpr hxy)
    (perpendicular ha hb) (perpendicular ha hc) (bisector ha)
  rw [sum_projection ha hb,sum_projection ha hc] at z
  simp only [reflectionGram,reflectionWeight,reflectionDot_eq,projection,
    real_inner_comm (b-a) (c-a)]
  exact z

theorem reflection_eq (hxy : x ≠ y) (ha : ‖x-a‖^2 = ‖y-a‖^2)
    (hb : ‖x-b‖^2 = ‖y-b‖^2) (hc : ‖x-c‖^2 = ‖y-c‖^2)
    (hd : reflectionGram a b c ≠ 0) :
    y = reflected a b c x := by
  have z := congrArg (fun t : V => (reflectionGram a b c)⁻¹ • t)
    (reflection_sum hxy ha hb hc)
  dsimp only at z
  rw [inv_smul_smul₀ hd,smul_add,smul_smul,smul_smul,← div_eq_inv_mul,
    ← div_eq_inv_mul] at z
  rw [reflected,add_assoc,← z]
  module

assert_kernel_only reflection_sum
assert_kernel_only reflection_eq

end

end TetraStereo.Combinatorics.Universal.Choice
