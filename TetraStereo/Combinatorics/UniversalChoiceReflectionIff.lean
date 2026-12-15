import TetraStereo.Combinatorics.UniversalChoiceReflection

/-!
# Exact elimination of a second site with the same three anchor distances

The affine candidate always has the required distances. Hence the
entire sphere intersection consists of x and the candidate, which may
coincide. This is an equivalence including the coplanar case.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open HexagonStrip
open scoped InnerProductSpace

variable {a b c x y : V}

theorem reflectionWeight_eq (a b c x : V) :
    reflectionWeight a b c x =
      ‖c-a‖^2 * (2 * ⟪b-a,x-a⟫_ℝ) - ⟪b-a,c-a⟫_ℝ * (2 * ⟪c-a,x-a⟫_ℝ) := by
  have d (t : V) : ‖t-a‖^2 + ‖x-a‖^2 - ‖x-t‖^2 = 2 * ⟪t-a,x-a⟫_ℝ := by
    rw [norm_sub_rev x t,← reflectionDot_eq,reflectionDot]
    ring
  rw [reflectionWeight,d,d,reflectionDot_eq]

theorem reflected_sum (a b c x : V) (hd : reflectionGram a b c ≠ 0) :
    reflectionGram a b c • (x + reflected a b c x - (2:ℝ) • a) =
      reflectionWeight a b c x • (b-a) + reflectionWeight a c b x • (c-a) := by
  rw [show x + reflected a b c x - (2:ℝ) • a =
      (reflectionWeight a b c x / reflectionGram a b c) • (b-a) +
      (reflectionWeight a c b x / reflectionGram a b c) • (c-a) by
        unfold reflected
        module,
    smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hd,mul_div_cancel₀ _ hd]

private theorem normal (hd : reflectionGram a b c ≠ 0)
    (hs : reflectionGram a b c • (x + y - (2:ℝ) • a) =
      reflectionWeight a b c x • (b-a) + reflectionWeight a c b x • (c-a)) :
    ⟪b-a,x-y⟫_ℝ = 0 := by
  have h := congrArg (fun t : V => ⟪b-a,t⟫_ℝ) hs
  dsimp only at h
  rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,
    show x + y - (2:ℝ) • a = (2:ℝ) • (x-a) - (x-y) by module,inner_sub_right,
    real_inner_smul_right] at h
  apply sub_eq_self.mp
  apply mul_left_cancel₀ hd
  exact h.trans (by
    rw [reflectionWeight_eq,reflectionWeight_eq,reflectionGram,reflectionDot_eq,
      real_inner_comm (b-a) (c-a)]
    ring)

private theorem at_anchor (a x y : V) :
    ‖x-a‖^2 - ‖y-a‖^2 = ⟪x + y - (2:ℝ) • a,x-y⟫_ℝ := by
  rw [show x + y - (2:ℝ) • a = (x-a) + (y-a) by module,
    ← sub_sub_sub_cancel_right x y a,inner_sub_right,inner_add_left,inner_add_left,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (x-a) (y-a)]
  ring

theorem reflected_distances (a b c x : V) (hd : reflectionGram a b c ≠ 0) :
    ‖x-a‖^2 = ‖reflected a b c x-a‖^2 ∧
    ‖x-b‖^2 = ‖reflected a b c x-b‖^2 ∧
    ‖x-c‖^2 = ‖reflected a b c x-c‖^2 := by
  let y := reflected a b c x
  have h := reflected_sum a b c x hd
  have swap : reflectionGram a c b = reflectionGram a b c := by
    rw [reflectionGram,reflectionGram,reflectionDot_eq,reflectionDot_eq,
      real_inner_comm (b-a) (c-a),mul_comm]
  have b0 : ⟪b-a,x-y⟫_ℝ = 0 := normal hd h
  have c0 : ⟪c-a,x-y⟫_ℝ = 0 := normal (a := a) (c := b)
    (by rw [swap]; exact hd) (by rw [swap,add_comm (_ • (c-a))]; exact h)
  have a0 : ⟪x + y - (2:ℝ) • a,x-y⟫_ℝ = 0 := by
    have e := congrArg (fun t : V => ⟪t,x-y⟫_ℝ) h
    dsimp only at e
    rw [real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      b0,c0,mul_zero,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hd
  have from_zero (t : V) (ht : ⟪t-a,x-y⟫_ℝ = 0) : ‖x-t‖^2 = ‖y-t‖^2 := by
    apply sub_eq_zero.mp
    rw [at_anchor,show x + y - (2:ℝ) • t = x + y - (2:ℝ) • a - (2:ℝ) • (t-a) by module,
      inner_sub_left,real_inner_smul_left,a0,ht,mul_zero,sub_zero]
  exact ⟨sub_eq_zero.mp ((at_anchor a x y).trans a0),from_zero b b0,from_zero c c0⟩

theorem three_spheres_iff (hd : reflectionGram a b c ≠ 0) (x y : V) :
    (‖x-a‖^2 = ‖y-a‖^2 ∧ ‖x-b‖^2 = ‖y-b‖^2 ∧ ‖x-c‖^2 = ‖y-c‖^2) ↔
    y = x ∨ y = reflected a b c x := by
  constructor
  · rintro ⟨ha,hb,hc⟩
    by_cases h : x = y
    · exact Or.inl h.symm
    exact Or.inr (reflection_eq h ha hb hc hd)
  rintro (rfl | rfl)
  · exact ⟨rfl,rfl,rfl⟩
  exact reflected_distances _ _ _ _ hd

assert_kernel_only reflected_distances
assert_kernel_only three_spheres_iff

end TetraStereo.Combinatorics.Universal.Choice
