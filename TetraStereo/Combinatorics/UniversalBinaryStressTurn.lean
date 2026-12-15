import TetraStereo.Combinatorics.UniversalBinaryStressIdentity

/-!
# Testing a scalar form by three synchronized normal displacements

Each displacement follows a rational parametrization of its sphere.
After division by a common positive square the limit at zero reads off
the quadratic form on any prescribed three scalars. The construction
uses one common normal, possible in three spatial dimensions.
-/

namespace TetraStereo.Combinatorics.Universal.Binary.Stress
open HexagonStrip Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {u v i j k n : V} {r a b c : ℝ}

private def direction (i n : V) (x t : ℝ) : V :=
  (x/(1+(x*t)^2)) • (n - (x*t) • i)

private theorem sphere_step (hi : ‖i‖ = r) (hn : ‖n‖ = r)
    (orth : ⟪i,n⟫_ℝ = 0) (s : ℝ) :
    ‖i + (2*s/(1+s^2)) • (n - s • i)‖ = r := by
  have p : 0 ≤ r := hi ▸ norm_nonneg i
  have h : 0 < 1+s^2 := by positivity
  have h' : ⟪n,i⟫_ℝ = 0 := by rw [real_inner_comm,orth]
  apply (sq_eq_sq₀ (norm_nonneg _) p).mp
  rw [norm_add_sq_real,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,orth,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    norm_sub_sq_real,real_inner_smul_right,h',norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hi,hn]
  field_simp
  ring

private theorem turn (hi : ‖i‖ = r) (hn : ‖n‖ = r)
    (orth : ⟪i,n⟫_ℝ = 0) (x t : ℝ) :
    ‖i + (2*t) • direction i n x t‖ = r := by
  rw [direction,smul_smul,show 2*t*(x/(1+(x*t)^2)) = 2*(x*t)/(1+(x*t)^2) by ring]
  exact sphere_step hi hn orth (x*t)

theorem Peak.psd (p : Peak u v r i j k) (m : Balance u v i j k a b c) (hr : 0 < r) :
    PSD a b c := by
  obtain ⟨q,hq,iq,jq,kq⟩ := m.normal (norm_ne_zero_iff.mp (by rw [p.first]; exact hr.ne'))
  let n := r • q
  have hn : ‖n‖ = r := by rw [show n = r • q by rfl,norm_smul,Real.norm_of_nonneg hr.le,hq,mul_one]
  have ip : ⟪i,n⟫_ℝ = 0 := by rw [show n = r • q by rfl,real_inner_smul_right,iq,mul_zero]
  have jp : ⟪j,n⟫_ℝ = 0 := by rw [show n = r • q by rfl,real_inner_smul_right,jq,mul_zero]
  have kp : ⟪k,n⟫_ℝ = 0 := by rw [show n = r • q by rfl,real_inner_smul_right,kq,mul_zero]
  intro x y z
  let f := fun t : ℝ => remainder a b c (direction i n x t)
    (direction j n y t) (direction k n z t)
  have cont : Continuous f := by
    unfold f remainder direction
    fun_prop (disch := intro; positivity)
  have lim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have g : f 0 ≤ 0 := by
    apply le_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have ok := p.on_sphere m (turn p.center hn ip x t)
      (turn p.first hn jp y t) (turn p.second hn kp z t)
    rw [remainder_smul] at ok
    exact nonpos_of_mul_nonpos_right ok (by positivity)
  simp only [f,direction,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,div_one,
    zero_smul,sub_zero,remainder_axis,hn] at g
  exact nonpos_of_mul_nonpos_right g (sq_pos_of_pos hr)

assert_kernel_only Peak.psd
end
end TetraStereo.Combinatorics.Universal.Binary.Stress
