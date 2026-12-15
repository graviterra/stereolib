import TetraStereo.Combinatorics.UniversalPathGluing
import TetraStereo.Combinatorics.HexagonNormal

/-! # The full pointwise stabilizer of a noncollinear star -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Gluing
open HexagonStrip Submodule
open scoped InnerProductSpace
noncomputable section

def reflectAt (o n : V) : Motion :=
  (IsometryEquiv.vaddConst o : Motion).symm.trans
    ((ℝ ∙ n)ᗮ.reflection.toIsometryEquiv.trans (IsometryEquiv.vaddConst o))

theorem formula (o n x : V) :
    reflectAt o n x = x - (2 * (⟪n,x-o⟫_ℝ / ‖n‖^2)) • n := by
  change (ℝ ∙ n)ᗮ.reflection (x-o) + o = _
  rw [reflection_orthogonal_apply,reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id,id_eq,two_smul]
  module

variable {F : Motion} {o a b x n : V}

theorem reflect_fixed (n0 : n ≠ 0) : reflectAt o n x = x ↔ ⟪n,x-o⟫_ℝ = 0 := by
  have h : ‖n‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr n0)
  rw [formula,sub_eq_self,smul_eq_zero]
  simp [n0,h,div_eq_zero_iff]

private theorem perp (fixO : F o = o) (fixA : F a = a) (x : V) :
    ⟪F x-x,a-o⟫_ℝ = 0 := by
  have e := Atlas.inner_of_distances (p := id) (q := F) (motion_iff.mpr ⟨F,fun _ => rfl⟩)
    x o a o
  simp only [id_eq,fixO,fixA,inner_sub_left] at e
  rw [inner_sub_left]
  linarith

private theorem normal_line (n0 : n ≠ 0) (hn : n = cp (a-o) (b-o))
    (fixO : F o = o) (fixA : F a = a) (fixB : F b = b) (x : V) :
    ∃ t : ℝ, F x-x = t • n := by
  let u := F x-x
  have v : cp u n = 0 := by
    rw [hn,triple_cp,perp fixO fixA,perp fixO fixB]
    simp
  have w : cp n (cp u n) = 0 := by
    rw [v]
    ext i
    fin_cases i <;> simp [cp]
  rw [triple_cp,real_inner_self_eq_norm_sq,sub_eq_zero] at w
  have h : ‖n‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr n0)
  refine ⟨(‖n‖^2)⁻¹ * ⟪n,u⟫_ℝ,?_⟩
  rw [← smul_smul,← w,smul_smul,inv_mul_cancel₀ h,one_smul]

theorem solid_fix (n0 : n ≠ 0) (hn : n = cp (a-o) (b-o))
    (fixO : F o = o) (fixA : F a = a) (fixB : F b = b)
    (fixX : F x = x) (off : ⟪n,x-o⟫_ℝ ≠ 0) : F = 1 := by
  apply IsometryEquiv.ext
  intro y
  obtain ⟨t,e⟩ := normal_line n0 hn fixO fixA fixB y
  have k := perp fixO fixX y
  rw [e,real_inner_smul_left] at k
  rw [(mul_eq_zero.mp k).resolve_right off,zero_smul,sub_eq_zero] at e
  exact e

theorem refl_pair (n0 : n ≠ 0) (hn : n = cp (a-o) (b-o)) :
    reflectAt o n o = o ∧ reflectAt o n a = a ∧ reflectAt o n b = b := by
  rw [reflect_fixed n0,reflect_fixed n0,reflect_fixed n0,hn,sub_self,inner_zero_right]
  refine ⟨rfl,?_⟩
  constructor <;> simp [cp,PiLp.inner_apply,Fin.sum_univ_succ] <;> ring

theorem triangle_fix (n0 : n ≠ 0) (hn : n = cp (a-o) (b-o))
    (fixO : F o = o) (fixA : F a = a) (fixB : F b = b) :
    F = 1 ∨ F = reflectAt o n := by
  let y := n+o
  have h : ‖n‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr n0)
  have yn : ⟪n,y-o⟫_ℝ ≠ 0 := by rw [show y-o=n by simp [y],real_inner_self_eq_norm_sq]; exact h
  obtain ⟨t,e⟩ := normal_line n0 hn fixO fixA fixB y
  rw [sub_eq_iff_eq_add] at e
  have d := F.dist_eq y o
  rw [fixO,e,dist_eq_norm,dist_eq_norm,add_sub_assoc,show y-o=n by simp [y],
    show t • n + n = (t+1) • n by rw [add_smul,one_smul],norm_smul] at d
  have s : |t+1| = 1 := by
    rw [Real.norm_eq_abs] at d
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr n0) (d.trans (one_mul _).symm)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp s with eq|eq
  · left
    rw [show t=0 by linarith,zero_smul,zero_add] at e
    exact solid_fix n0 hn fixO fixA fixB e yn
  have ey : F y = reflectAt o n y := by
    rw [e,formula,show y-o=n by simp [y],real_inner_self_eq_norm_sq,div_self h,
      show t = -2 by linarith]
    module
  obtain ⟨u,v,w⟩ := refl_pair n0 hn
  have fixed (z : V) (hf : F z = reflectAt o n z) :
      ((reflectAt o n)⁻¹ * F) z = z := by
    rw [IsometryEquiv.mul_apply,hf,IsometryEquiv.inv_apply_self]
  have iden := solid_fix n0 hn (fixed o (fixO.trans u.symm)) (fixed a (fixA.trans v.symm))
    (fixed b (fixB.trans w.symm)) (fixed y ey) yn
  exact .inr (inv_mul_eq_one.mp iden).symm

assert_kernel_only formula
assert_kernel_only reflect_fixed
assert_kernel_only solid_fix
assert_kernel_only triangle_fix
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Gluing
