import TetraStereo.Combinatorics.UniversalStereo
import TetraStereo.Combinatorics.HexagonOrbitFrame

/-!
# A common angular margin inside a transverse cone

For two non-antipodal extreme unit rays in the plane normal to the axis,
their sum has its smallest inner product on the extreme rays. The proof
uses oriented areas as nonnegative coefficients, without an angular chart.
-/
namespace TetraStereo.Combinatorics.Universal.Twist
open HexagonStrip HexagonOrbit
open scoped InnerProductSpace

private theorem resolve (axis u v w : V) :
    det w u v • axis + (det axis w v • u + det axis u w • v) =
      det axis u v • w := by
  ext i
  fin_cases i <;> simp [det] <;> ring

theorem planar_resolve {axis u v w : V} (axis_ne : axis ≠ 0)
    (hu : ⟪axis,u⟫_ℝ = 0) (hv : ⟪axis,v⟫_ℝ = 0) (hw : ⟪axis,w⟫_ℝ = 0) :
    det axis w v • u + det axis u w • v = det axis u v • w := by
  have eq := resolve axis u v w
  have dot := congrArg (fun z => ⟪axis,z⟫_ℝ) eq
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hu,hv,hw,mul_zero,add_zero] at dot
  have zero := (mul_eq_zero.mp dot).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr axis_ne)).ne'
  simpa only [zero,zero_smul,zero_add] using eq

variable {ι : Type} {axis : V} {U : ι → V} {x y : ι}

theorem cone (norm : ∀ i, ‖U i‖ = 1) (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0)
    (pos : 0 < det axis (U x) (U y))
    (between : ∀ i, 0 ≤ det axis (U x) (U i) ∧ 0 ≤ det axis (U i) (U y)) :
    ∀ i, 1 + ⟪U x,U y⟫_ℝ ≤ ⟪U x+U y,U i⟫_ℝ := by
  intro i
  have ne : axis ≠ 0 := by
    rintro rfl
    simp [det] at pos
  obtain ⟨left,right⟩ := between i
  have eq := planar_resolve ne (orth x) (orth y) (orth i)
  have tri := norm_add_le (det axis (U i) (U y) • U x) (det axis (U x) (U i) • U y)
  rw [eq] at tri
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos pos,abs_of_nonneg left,
    abs_of_nonneg right,norm,mul_one] at tri
  have nn : 0 ≤ 1 + ⟪U x,U y⟫_ℝ := by
    have sq := sq_nonneg ‖U x + U y‖
    rw [norm_add_sq_real,norm,norm] at sq
    linarith
  have dot := congrArg (fun z => ⟪U x+U y,z⟫_ℝ) eq
  simp only [inner_add_right,real_inner_smul_right,inner_add_left,real_inner_self_eq_norm_sq,
    norm,one_pow,real_inner_comm (U x) (U y)] at dot
  apply le_of_mul_le_mul_left _ pos
  rw [inner_add_left]
  linarith only [dot,mul_le_mul_of_nonneg_right tri nn]

theorem collinear (norm : ∀ i, ‖U i‖ = 1) (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0)
    (axis_ne : axis ≠ 0) (flat : ∀ i, det axis (U x) (U i) = 0)
    (nonanti : ∀ i, -1 < ⟪U x,U i⟫_ℝ) : ∀ i, U i = U x := by
  intro i
  have h := mixed_gram axis (U x) (U i) axis (U x) (U i)
  simp only [flat,orth,real_inner_self_eq_norm_sq,norm,one_pow,real_inner_comm (U x) (U i),
    one_mul,zero_mul,sub_zero,add_zero] at h
  have e := (mul_eq_zero.mp h.symm).resolve_left (sq_pos_of_pos (norm_pos_iff.mpr axis_ne)).ne'
  have p : 0 < 1 + ⟪U x,U i⟫_ℝ := by linarith [nonanti i]
  have v : (1 + ⟪U x,U i⟫_ℝ) * (1 - ⟪U x,U i⟫_ℝ) = 0 := by linarith only [e]
  have d := (mul_eq_zero.mp v).resolve_left p.ne'
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,norm,norm,real_inner_comm (U x) (U i)]
  linarith

assert_kernel_only planar_resolve
assert_kernel_only cone
assert_kernel_only collinear
end TetraStereo.Combinatorics.Universal.Twist
