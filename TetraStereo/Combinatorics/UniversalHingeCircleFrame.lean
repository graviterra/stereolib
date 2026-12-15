import TetraStereo.Combinatorics.HexagonNormal
import Mathlib.Tactic.FieldSimp

/-! # A perpendicular pair for the circle of two-sphere intersections

The axis need not be normalized. A vector orthogonal to both tangential
directions is parallel to this axis, even if the vector itself is zero. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

structure CircleFrame (d : V) where
  u : V
  v : V
  u_unit : ‖u‖ = 1
  v_unit : ‖v‖ = 1
  du : ⟪d,u⟫_ℝ = 0
  dv : ⟪d,v⟫_ℝ = 0
  uv : ⟪u,v⟫_ℝ = 0
  axial : ∀ z : V, ⟪z,u⟫_ℝ = 0 → ⟪z,v⟫_ℝ = 0 → ∃ t : ℝ, z = t • d

private theorem unit_perp (d : V) : ∃ u : V, ‖u‖ = 1 ∧ ⟪d,u⟫_ℝ = 0 := by
  by_cases e : d 0 = 0
  · refine ⟨!₂[1,0,0],?_,?_⟩
    · have eq : ‖(!₂[1,0,0] : V)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
        simp [Fin.sum_univ_succ]
      nlinarith [norm_nonneg (!₂[1,0,0] : V)]
    simp [PiLp.inner_apply,Fin.sum_univ_succ,e]
  let w : V := !₂[-d 1,d 0,0]
  have ne : w ≠ 0 := by
    intro h
    exact e (show w 1 = 0 by rw [h]; rfl)
  have dw : ⟪d,w⟫_ℝ = 0 := by simp [w,PiLp.inner_apply,Fin.sum_univ_succ]; ring
  refine ⟨‖w‖⁻¹ • w,?_,by rw [real_inner_smul_right,dw,mul_zero]⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]

theorem circleFrame_first (d u : V) (hd : d ≠ 0) (hu : ‖u‖ = 1)
    (du : ⟪d,u⟫_ℝ = 0) : ∃ F : CircleFrame d, F.u = u := by
  have dn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have h := cp_norm d u
  rw [du,hu] at h
  have eq : ‖cp d u‖ = ‖d‖ := by nlinarith [norm_nonneg d,norm_nonneg (cp d u)]
  have a : ⟪d,cp d u⟫_ℝ = 0 := by simp [cp,PiLp.inner_apply,Fin.sum_univ_succ]; ring
  have b : ⟪u,cp d u⟫_ℝ = 0 := by simp [cp,PiLp.inner_apply,Fin.sum_univ_succ]; ring
  refine ⟨⟨u,‖d‖⁻¹ • cp d u,hu,?_,du,?_,?_,?_⟩,rfl⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),eq,inv_mul_cancel₀ dn]
  · rw [real_inner_smul_right,a,mul_zero]
  · rw [real_inner_smul_right,b,mul_zero]
  intro z zu zv
  rw [real_inner_smul_right] at zv
  have zn := (mul_eq_zero.mp zv).resolve_left (inv_ne_zero dn)
  have id : cp u (cp d u) = d := by
    rw [triple_cp,real_inner_self_eq_norm_sq,hu,real_inner_comm d u,du]
    simp
  have zero : cp z d = 0 := by
    calc
      _ = cp z (cp u (cp d u)) := by rw [id]
      _ = 0 := by rw [triple_cp,zn,zu]; simp
  have vec : cp d (cp z d) = 0 := by
    rw [zero]
    ext i
    fin_cases i <;> simp [cp]
  rw [triple_cp,real_inner_self_eq_norm_sq,sub_eq_zero] at vec
  refine ⟨⟪d,z⟫_ℝ / ‖d‖^2,?_⟩
  rw [div_eq_inv_mul,mul_smul,← vec,inv_smul_smul₀ (pow_ne_zero 2 dn)]

theorem circleFrame_exists (d : V) (hd : d ≠ 0) : Nonempty (CircleFrame d) := by
  obtain ⟨u,hu,du⟩ := unit_perp d
  obtain ⟨F,_⟩ := circleFrame_first d u hd hu du
  exact ⟨F⟩

theorem circleFrame_aligned (d n : V) (hd : d ≠ 0) (hn : n ≠ 0) (ort : ⟪n,d⟫_ℝ = 0) :
    ∃ F : CircleFrame d, ⟪n,F.u⟫_ℝ = 0 ∧ 0 < ⟪n,F.v⟫_ℝ := by
  have pos := norm_pos_iff.mpr hn
  have unit : ‖‖n‖⁻¹ • n‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ pos.ne']
  have dn : ⟪d,‖n‖⁻¹ • n⟫_ℝ = 0 := by
    rw [real_inner_smul_right,real_inner_comm n d,ort,mul_zero]
  obtain ⟨F,first⟩ := circleFrame_first d _ hd unit dn
  have ortho := F.uv
  rw [first,real_inner_smul_left] at ortho
  refine ⟨⟨F.v,F.u,F.v_unit,F.u_unit,F.dv,F.du,?_,fun z x y => F.axial z y x⟩,
    (mul_eq_zero.mp ortho).resolve_left (inv_ne_zero pos.ne'),?_⟩
  · rw [real_inner_comm F.u F.v,F.uv]
  change 0 < ⟪n,F.u⟫_ℝ
  rw [first,real_inner_smul_right,real_inner_self_eq_norm_sq]
  positivity

assert_kernel_only circleFrame_first
assert_kernel_only circleFrame_exists
assert_kernel_only circleFrame_aligned
end
end TetraStereo.Combinatorics.Universal.Hinge
