import TetraStereo.Combinatorics.UniversalChoiceReflectionIff

/-!
# Height test from six squared distances

The remaining apex separation has a closed expression. It is zero
exactly when no distinct second site exists. The criterion includes
tangency and uses neither square roots nor numerical tolerances.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open HexagonStrip
open scoped InnerProductSpace

variable {a b c x : V}

noncomputable def reflectionGap (a b c x : V) :=
  4 * ‖x-a‖^2 -
    (reflectionWeight a b c x * (‖b-a‖^2 + ‖x-a‖^2 - ‖x-b‖^2) +
     reflectionWeight a c b x * (‖c-a‖^2 + ‖x-a‖^2 - ‖x-c‖^2)) / reflectionGram a b c

private theorem twice_inner (a b x : V) :
    ‖b-a‖^2 + ‖x-a‖^2 - ‖x-b‖^2 = 2 * ⟪b-a,x-a⟫_ℝ := by
  rw [norm_sub_rev x b,← reflectionDot_eq,reflectionDot]
  ring

private theorem midpoint (a x y : V) (h : ‖x-a‖^2 = ‖y-a‖^2) :
    2 * ⟪x + y - (2:ℝ) • a,x-a⟫_ℝ = 4 * ‖x-a‖^2 - ‖x-y‖^2 := by
  rw [show x + y - (2:ℝ) • a = (x-a) + (y-a) by module,
    ← sub_sub_sub_cancel_right x y a,inner_add_left,real_inner_self_eq_norm_sq,
    norm_sub_sq_real (x-a) (y-a),real_inner_comm (x-a) (y-a),h]
  ring

theorem reflectionGap_eq (a b c x : V) (hd : reflectionGram a b c ≠ 0) :
    reflectionGap a b c x = ‖x - reflected a b c x‖^2 := by
  have h := congrArg (fun t : V => ⟪t,x-a⟫_ℝ) (reflected_sum a b c x hd)
  dsimp only at h
  rw [real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left] at h
  rw [reflectionGap,twice_inner,twice_inner]
  apply (show ∀ u v w : ℝ, u-w=v → u-v=w by intros; linarith)
  rw [eq_div_iff hd,
    ← midpoint _ _ _ (reflected_distances a b c x hd).1]
  linarith only [h]

theorem other_site_iff (hd : reflectionGram a b c ≠ 0) (x : V) :
    (∃ y, x ≠ y ∧ ‖x-a‖^2 = ‖y-a‖^2 ∧ ‖x-b‖^2 = ‖y-b‖^2 ∧ ‖x-c‖^2 = ‖y-c‖^2) ↔
    0 < reflectionGap a b c x := by
  rw [reflectionGap_eq _ _ _ _ hd]
  constructor
  · rintro ⟨y,hxy,ha,hb,hc⟩
    rw [← reflection_eq hxy ha hb hc hd]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
  intro h
  refine ⟨_,?_,reflected_distances _ _ _ _ hd⟩
  intro eq
  rw [sub_eq_zero.mpr eq,norm_zero] at h
  norm_num at h

theorem unit_pair (h₁ : ‖b-a‖^2 = 1) (h₂ : ‖c-a‖^2 = 1) (h₃ : ‖b-c‖^2 = 1)
    (ha : ‖x-a‖^2 = 1) (hb : ‖x-b‖^2 = 1) (hc : ‖x-c‖^2 = 1) :
    reflected a b c x = (2/3:ℝ) • (a+b+c) - x ∧
    ‖x - reflected a b c x‖^2 = 8/3 := by
  have h₄ : ‖c-b‖^2 = 1 := by rw [norm_sub_rev,h₃]
  have hd : reflectionGram a b c ≠ 0 := by
    norm_num [reflectionGram,reflectionDot,h₁,h₂,h₃]
  constructor
  · norm_num [reflected,reflectionWeight,reflectionGram,reflectionDot,h₁,h₂,h₃,h₄,ha,hb,hc]
    module
  rw [← reflectionGap_eq _ _ _ _ hd]
  norm_num [reflectionGap,reflectionWeight,reflectionGram,reflectionDot,h₁,h₂,h₃,h₄,ha,hb,hc]

assert_kernel_only reflectionGap_eq
assert_kernel_only other_site_iff
assert_kernel_only unit_pair

end TetraStereo.Combinatorics.Universal.Choice
