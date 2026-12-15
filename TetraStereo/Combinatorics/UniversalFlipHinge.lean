import TetraStereo.Combinatorics.UniversalFlipLiftRotate

/-!
# Releasing a vertex while preserving its two incident lengths

A continuous family of reflection planes through both fixed neighbors
first fixes the vertex, then moves it off its initial location. This
works for every noncollinear hinge. A separate proper rotation brings
two independently movable rays to a right angle.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open HexagonStrip UniversalStereo.Shape Submodule
open scoped InnerProductSpace unitInterval

private theorem normal (u v : V) : ∃ n : V, n ≠ 0 ∧ ⟪u,n⟫_ℝ = 0 ∧ ⟪v,n⟫_ℝ = 0 := by
  let pair : Bool → V := fun i => if i then u else v
  let U := span ℝ (Set.range pair)
  have h : Uᗮ ≠ ⊥ := by
    rw [Ne,orthogonal_eq_bot_iff]
    intro e
    have le : Module.finrank ℝ U ≤ Fintype.card Bool := finrank_range_le_card pair
    rw [e,finrank_top] at le
    norm_num [V] at le
  obtain ⟨n,hn,ne⟩ := exists_mem_ne_zero_of_ne_bot h
  exact ⟨n,ne,hn u (subset_span ⟨true,rfl⟩),hn v (subset_span ⟨false,rfl⟩)⟩

theorem turn_any (x a b : V) :
    ∃ R : I → Motion, R 0 = 1 ∧ (∀ z : V, Continuous fun t => R t z) ∧
      ⟪R 1 (a-x),b-x⟫_ℝ = 0 := by
  obtain ⟨n,nz,_,bn⟩ := normal (a-x) (b-x)
  let y := (‖a-x‖ / ‖n‖) • n
  have len : ‖a-x‖ = ‖y‖ := by
    rw [show y = (‖a-x‖ / ‖n‖) • n from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr nz)]
  obtain ⟨A,proper,_,e⟩ := align 0 (a-x) y len (by simp)
  obtain ⟨R,h0,h1,cont⟩ := rotationPath A proper
  refine ⟨R,h0,fun z => cont (fun _ => z) continuous_const,?_⟩
  rw [h1,e,real_inner_comm]
  unfold y
  rw [real_inner_smul_right,bn,mul_zero]

/-- When both incident edges have positive length, turning one ray
produces a hinge that can be released. -/
theorem turn (x a b : V) (_ha : a ≠ x) (_hb : b ≠ x) :
    ∃ R : I → Motion, R 0 = 1 ∧ (∀ z : V, Continuous fun t => R t z) ∧
      ⟪R 1 (a-x),b-x⟫_ℝ = 0 := turn_any x a b

private theorem tilt (x a b : V) (m : I → V)
    (cm : Continuous m) (nz : ∀ t, m t ≠ 0) (axis : ∀ t, ⟪a-b,m t⟫_ℝ = 0)
    (start : ⟪a-x,m 0⟫_ℝ = 0) (finish : ⟪a-x,m 1⟫_ℝ ≠ 0) :
    ∃ y, y ≠ x ∧ JoinedIn {z : V | ‖z-a‖ = ‖x-a‖ ∧ ‖z-b‖ = ‖x-b‖} x y := by
  let R (t : I) : Motion := (ℝ ∙ m t)ᗮ.reflection
  let z (t : I) := a - R t (a-x)
  have c : Continuous z := by
    unfold z R
    apply continuous_const.sub
    simp only [reflection_orthogonal_apply,reflection_singleton_apply,
      RCLike.ofReal_real_eq_id,id_eq,two_smul]
    have h := (cm.inner (continuous_const (y := a-x))).div (cm.norm.pow 2)
      (fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (nz t)))
    exact (((h.smul cm).add (h.smul cm)).sub continuous_const).neg
  have src : z 0 = x := by
    have fix : R 0 (a-x) = a-x :=
      reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_left.mpr start)
    unfold z
    rw [fix,sub_sub_cancel]
  have dst : z 1 ≠ x := by
    intro e
    have fix : R 1 (a-x) = a-x := by unfold z at e; linear_combination (norm := module) -e
    exact finish (mem_orthogonal_singleton_iff_inner_left.mp
      ((reflection_eq_self_iff (K := (ℝ ∙ m 1)ᗮ) (a-x)).mp fix))
  let γ : Path x (z 1) := ⟨⟨z,c⟩,src,rfl⟩
  refine ⟨_,dst,γ,fun t => ?_⟩
  have fix : R t (a-b) = a-b :=
    reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_left.mpr (axis t))
  have left : a-z t = R t (a-x) := by unfold z; module
  have right : b-z t = R t (b-x) := by
    rw [show b-x = (a-x)-(a-b) by module,map_sub,fix,← left]
    module
  change ‖z t-a‖ = ‖x-a‖ ∧ ‖z t-b‖ = ‖x-b‖
  rw [norm_sub_rev (z t) a,norm_sub_rev x a,norm_sub_rev (z t) b,norm_sub_rev x b,
    left,right,(R t).norm_map,(R t).norm_map]
  exact ⟨rfl,rfl⟩

theorem unpin_area (x a b : V)
    (h : 0 < ‖a-x‖^2 * ‖b-x‖^2 - ⟪a-x,b-x⟫_ℝ^2) :
    ∃ y, y ≠ x ∧ JoinedIn {z : V | ‖z-a‖ = ‖x-a‖ ∧ ‖z-b‖ = ‖x-b‖} x y := by
  let u := a-x
  let v := b-x
  let d := ‖u‖^2 * ‖v‖^2 - ⟪u,v⟫_ℝ^2
  let w := (‖v‖^2 - ⟪u,v⟫_ℝ) • u + (‖u‖^2 - ⟪u,v⟫_ℝ) • v
  obtain ⟨n,nz,un,vn⟩ := normal u v
  have uw : ⟪u,w⟫_ℝ = d := by
    simp only [w,d,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  have vw : ⟪v,w⟫_ℝ = d := by
    simp only [w,d,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_comm u v]
    ring
  have wn : ⟪w,n⟫_ℝ = 0 := by
    simp only [w,inner_add_left,real_inner_smul_left,un,vn,mul_zero,add_zero]
  let m (t : I) := n + (t:ℝ) • w
  apply tilt x a b m (by unfold m; fun_prop)
  · intro t e
    have bad : ⟪m t,n⟫_ℝ = 0 := by rw [e,inner_zero_left]
    unfold m at bad
    rw [inner_add_left,real_inner_smul_left,wn,mul_zero,add_zero,
      real_inner_self_eq_norm_sq] at bad
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr nz) bad
  · intro t
    rw [show a-b = u-v by unfold u v; module]
    simp only [m,inner_sub_left,inner_add_right,real_inner_smul_right,un,vn,uw,vw,sub_self,add_zero]
  · change ⟪u,m 0⟫_ℝ = 0
    simp [m,un]
  · change ⟪u,m 1⟫_ℝ ≠ 0
    simp only [m,inner_add_right,real_inner_smul_right,un,uw,zero_add,Set.Icc.coe_one,one_mul]
    exact h.ne'

theorem unpin (x a b : V) (ha : a ≠ x) (hb : b ≠ x) (orth : ⟪a-x,b-x⟫_ℝ = 0) :
    ∃ y, y ≠ x ∧ JoinedIn {z : V | ‖z-a‖ = ‖x-a‖ ∧ ‖z-b‖ = ‖x-b‖} x y := by
  apply unpin_area
  rw [orth,zero_pow (by decide : 2 ≠ 0),sub_zero]
  exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha)))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb)))

assert_kernel_only turn_any
assert_kernel_only turn
assert_kernel_only unpin_area
assert_kernel_only unpin
end TetraStereo.Combinatorics.Universal.Flip.Cone
