import TetraStereo.Combinatorics.UniversalHingeCircleFrame

/-!
# A worst bend on three spheres

Optimize over three surface displacements first. At fixed neighbors
the center's quadratic term is constant on the sphere. This reduces
each block optimum to a linear functional, including zero functionals.
-/

namespace TetraStereo.Combinatorics.Universal.Binary.Stress
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def bend (u v i j k : V) : ℝ := ⟪u+j-i,v+k-i⟫_ℝ

structure Peak (u v : V) (r : ℝ) (i j k : V) : Prop where
  center : ‖i‖ = r
  first : ‖j‖ = r
  second : ‖k‖ = r
  top : ∀ x y z : V, ‖x‖ = r → ‖y‖ = r → ‖z‖ = r → bend u v x y z ≤ bend u v i j k

variable {r : ℝ}

theorem peak_exists (u v : V) (hr : 0 ≤ r) : ∃ i j k : V, Peak u v r i j k := by
  let s := Metric.sphere (0 : V) r
  let x : V := !₂[r,0,0]
  have unit : x ∈ s := by
    rw [show s = Metric.sphere 0 r by rfl,Metric.mem_sphere,dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    simp [x,Fin.sum_univ_succ,sq]
  let f := fun z : V × V × V => bend u v z.1 z.2.1 z.2.2
  have c : Continuous f := by unfold f bend; fun_prop
  have sCompact : IsCompact s := isCompact_sphere _ _
  obtain ⟨⟨i,j,k⟩,mem,top⟩ := (sCompact.prod (sCompact.prod sCompact)).exists_isMaxOn
    ⟨(x,x,x),unit,unit,unit⟩ c.continuousOn
  simp only [s,Set.mem_prod,Metric.mem_sphere,dist_zero_right] at mem
  refine ⟨i,j,k,mem.1,mem.2.1,mem.2.2,?_⟩
  intro a b d ha hb hd
  apply top (show (a,b,d) ∈ s ×ˢ s ×ˢ s from ?_)
  simp only [s,Set.mem_prod,Metric.mem_sphere,dist_zero_right,ha,hb,hd,and_self]

/-- A zero objective permits every surface point and uses multiplier zero. -/
theorem normal_multiplier {g y : V} (hr : 0 < r) (hy : ‖y‖ = r)
    (best : ∀ x : V, ‖x‖ = r → ⟪g,x⟫_ℝ ≤ ⟪g,y⟫_ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ g = (2*a) • y := by
  by_cases z : g = 0
  · exact ⟨0,le_rfl,by simp [z]⟩
  have gp := norm_pos_iff.mpr z
  let x := (r/‖g‖) • g
  have hx : ‖x‖ = r := by
    rw [show x = (r/‖g‖) • g by rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ gp.ne']
  have b := best x hx
  rw [show x = (r/‖g‖) • g by rfl,real_inner_smul_right,real_inner_self_eq_norm_sq,
    sq,← mul_assoc,div_mul_cancel₀ _ gp.ne'] at b
  have hxy : r^2 ≤ ⟪x,y⟫_ℝ := by
    rw [show x = (r/‖g‖) • g by rfl,real_inner_smul_left]
    calc
      _ = r/‖g‖ * (r*‖g‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
  have same : x = y := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have e := norm_sub_sq_real x y
    rw [hx,hy] at e
    nlinarith only [e,hxy]
  refine ⟨‖g‖/(2*r),by positivity,?_⟩
  rw [← same,show x = (r/‖g‖) • g by rfl,smul_smul,
    show 2*(‖g‖/(2*r))*(r/‖g‖) = 1 by field_simp,one_smul]

assert_kernel_only peak_exists
assert_kernel_only normal_multiplier
end
end TetraStereo.Combinatorics.Universal.Binary.Stress
