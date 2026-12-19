import TetraStereo.Combinatorics.UniversalMolSpatialPencil

/-! # Volume parity of an axial registration

Each nontrivial reflection reverses every ordered volume. The initial
alignment in the direction r is the identity when r vanishes, so the
bit encoding orientation depends on that equality. The turn parameter
has no effect on orientation. No sign conclusion is needed at zero volume.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open HexagonStrip
open scoped InnerProductSpace

variable {a b : V}

theorem refl_sub (a x y : V) : refl a (x-y) = refl a x - refl a y := by
  simp only [refl,inner_sub_right,mul_sub,sub_div,sub_smul]
  abel

private theorem shift_det (a x y z : V) (u v w : ℝ) :
    det (x - u • a) (y - v • a) (z - w • a) =
      det x y z - (u * det a y z + v * det x a z + w * det x y a) := by
  simp only [det,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

private theorem inner_det (a x y z : V) :
    ⟪a,x⟫_ℝ * det a y z + ⟪a,y⟫_ℝ * det x a z + ⟪a,z⟫_ℝ * det x y a =
      ⟪a,a⟫_ℝ * det x y z := by
  simp only [PiLp.inner_apply]
  simp [det,Fin.sum_univ_three]
  ring

theorem refl_det (ha : a ≠ 0) (x y z : V) :
    det (refl a x) (refl a y) (refl a z) = -det x y z := by
  unfold refl
  rw [shift_det]
  have nz := (real_inner_self_pos.mpr ha).ne'
  field_simp
  linarith only [inner_det a x y z]

theorem axis_det (ha : a ≠ 0) (hb : b ≠ 0) (ab : ⟪a,b⟫_ℝ = 0)
    (t : ℝ) (bit : Bool) (x y z : V) :
    let H (x : V) := refl (pencil a b t) (if bit then refl a x else x)
    det (H x) (H y) (H z) = if bit then det x y z else -det x y z := by
  have ne := pencil_ne_of_ortho a b ha hb ab t
  cases bit <;> simp only [Bool.false_eq_true,if_false,if_true,refl_det ne,refl_det ha,neg_neg]

theorem registered_det (ha : a ≠ 0) (hb : b ≠ 0) (ab : ⟪a,b⟫_ℝ = 0)
    (t : ℝ) (bit : Bool) (r x y z : V) :
    let H (x : V) := refl (pencil a b t) (if bit then refl a (refl r x) else refl r x)
    det (H x) (H y) (H z) = if bit ^^ decide (r = 0) then -det x y z else det x y z := by
  have h := axis_det ha hb ab t bit (refl r x) (refl r y) (refl r z)
  dsimp only at h ⊢
  rw [h]
  by_cases hr : r = 0
  · subst r
    cases bit <;> simp [refl]
  cases bit <;> simp [hr,refl_det hr]

assert_kernel_only refl_sub
assert_kernel_only refl_det
assert_kernel_only axis_det
assert_kernel_only registered_det
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
