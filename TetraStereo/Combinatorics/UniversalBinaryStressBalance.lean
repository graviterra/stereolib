import TetraStereo.Combinatorics.UniversalBinaryStressSphere

/-!
# First-order balance forces a common normal

There is no genericity assumption. The center multiplier is at least
one, so the center displacement lies in the span of the other two,
even when a displaced bond vanishes.
-/

namespace TetraStereo.Combinatorics.Universal.Binary.Stress
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

structure Balance (u v i j k : V) (a b c : ℝ) : Prop where
  ha : 1 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  center : -((u+j-i)+(v+k-i)) = (2*a) • i
  first : v+k-i = (2*b) • j
  second : u+j-i = (2*c) • k

variable {u v i j k : V} {r a b c : ℝ}

theorem Peak.balance (p : Peak u v r i j k) (hr : 0 < r) :
    ∃ a b c, Balance u v i j k a b c := by
  have first (y : V) (hy : ‖y‖ = r) : ⟪v+k-i,y⟫_ℝ ≤ ⟪v+k-i,j⟫_ℝ := by
    have z := p.top i y k p.center hy p.second
    unfold bend at z
    rw [real_inner_comm,real_inner_comm (v+k-i) (u+j-i)] at z
    simp only [inner_sub_right,inner_add_right] at z
    linarith only [z]
  have second (z : V) (hz : ‖z‖ = r) : ⟪u+j-i,z⟫_ℝ ≤ ⟪u+j-i,k⟫_ℝ := by
    have t := p.top i j z p.center p.first hz
    simp only [bend,inner_sub_right,inner_add_right] at t
    linarith only [t]
  have fixed (x : V) : bend u v x j k =
      ⟪u+j,v+k⟫_ℝ + ⟪-((u+j)+(v+k)),x⟫_ℝ + ‖x‖^2 := by
    rw [bend,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
      inner_neg_left,inner_add_left (u+j) (v+k) x]
    linarith only [real_inner_comm x (v+k)]
  have center (x : V) (hx : ‖x‖ = r) :
      ⟪-((u+j)+(v+k)),x⟫_ℝ ≤ ⟪-((u+j)+(v+k)),i⟫_ℝ := by
    have t := p.top x j k hx p.first p.second
    rw [fixed,fixed,hx,p.center] at t
    linarith only [t]
  obtain ⟨a,ha,ai⟩ := normal_multiplier hr p.center center
  obtain ⟨b,hb,bj⟩ := normal_multiplier hr p.first first
  obtain ⟨c,hc,ck⟩ := normal_multiplier hr p.second second
  refine ⟨a+1,b,c,by linarith only [ha],hb,hc,?_,bj,ck⟩
  calc
    _ = -((u+j)+(v+k)) + (2:ℝ) • i := by rw [two_smul]; abel
    _ = _ := by rw [ai]; module

private theorem pair_normal (k : V) (hj : j ≠ 0) :
    ∃ n : V, ‖n‖ = 1 ∧ ⟪j,n⟫_ℝ = 0 ∧ ⟪k,n⟫_ℝ = 0 := by
  let s := ⟪k,j⟫_ℝ / ‖j‖^2
  have p : ⟪k-s • j,j⟫_ℝ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      show s = ⟪k,j⟫_ℝ / ‖j‖^2 by rfl,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hj)),sub_self]
  by_cases h : k-s • j = 0
  · obtain ⟨f⟩ := Hinge.circleFrame_exists j hj
    exact ⟨f.u,f.u_unit,f.du,by rw [sub_eq_zero.mp h,real_inner_smul_left,f.du,mul_zero]⟩
  obtain ⟨f,g,_⟩ := Hinge.circleFrame_aligned j (k-s • j) hj h p
  rw [inner_sub_left,real_inner_smul_left,f.du,mul_zero,sub_zero] at g
  exact ⟨f.u,f.u_unit,f.du,g⟩

theorem Balance.normal (m : Balance u v i j k a b c) (hj : j ≠ 0) :
    ∃ n : V, ‖n‖ = 1 ∧ ⟪i,n⟫_ℝ = 0 ∧ ⟪j,n⟫_ℝ = 0 ∧ ⟪k,n⟫_ℝ = 0 := by
  obtain ⟨n,hn,jn,kn⟩ := pair_normal k hj
  have e := congrArg (fun x : V => ⟪x,n⟫_ℝ) m.center
  dsimp only at e
  rw [m.first,m.second,inner_neg_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,jn,kn,mul_zero,mul_zero,add_zero,neg_zero] at e
  have nz : 2*a ≠ 0 := by linarith only [m.ha]
  exact ⟨n,hn,(mul_eq_zero.mp e.symm).resolve_left nz,jn,kn⟩

assert_kernel_only Peak.balance
assert_kernel_only Balance.normal
end
end TetraStereo.Combinatorics.Universal.Binary.Stress
