import TetraStereo.Combinatorics.UniversalRingFlexTurn

/-! # Breaking ties while preserving both incident lengths

Use two linear functionals to witness that three positions form a
nondegenerate triangle. This makes the open condition explicit.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section

def Triangle (x a b : V) : Prop :=
  ∃ u v : V, ⟪u,x-a⟫_ℝ * ⟪v,b-a⟫_ℝ ≠ ⟪v,x-a⟫_ℝ * ⟪u,b-a⟫_ℝ

variable {x a b c d : V}

theorem Triangle.swap (h : Triangle x a b) : Triangle a x b := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨u,v,fun eq => h ?_⟩
  simp only [inner_sub_right] at eq ⊢
  linarith only [eq]

theorem Triangle.flip (h : Triangle x a b) : Triangle b a x := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨v,u,by rw [mul_comm,mul_comm ⟪u,b-a⟫_ℝ]; exact h⟩

theorem Triangle.off (h : Triangle x a b) : Off (x-a) (b-a) := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨⟪v,b-a⟫_ℝ • u - ⟪u,b-a⟫_ℝ • v,?_,?_⟩
  · rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,mul_comm,sub_self]
  · rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,sub_ne_zero]
    rwa [mul_comm,mul_comm ⟪u,b-a⟫_ℝ]

theorem triangle_of_off (h : Off (x-a) (b-a)) (ne : b ≠ a) : Triangle x a b := by
  obtain ⟨u,ub,ux⟩ := h
  refine ⟨u,b-a,?_⟩
  rw [ub,mul_zero]
  exact mul_ne_zero ux (real_inner_self_pos.mpr (sub_ne_zero.mpr ne)).ne'

theorem triangle_stays {α : Type} [TopologicalSpace α] {f g k : α → V} {p : α}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k)
    (h : Triangle (f p) (g p) (k p)) :
    ∀ᶠ q in 𝓝 p, Triangle (f q) (g q) (k q) := by
  obtain ⟨u,v,h⟩ := h
  have cont : Continuous (fun q => ⟪u,f q-g q⟫_ℝ * ⟪v,k q-g q⟫_ℝ -
      ⟪v,f q-g q⟫_ℝ * ⟪u,k q-g q⟫_ℝ) := by fun_prop
  filter_upwards [cont.continuousAt.tendsto.eventually_ne (sub_ne_zero.mpr h)]
    with q e using ⟨u,v,sub_ne_zero.mp e⟩

theorem repair_line (hx : Triangle x a b) (cd : c ≠ d) (bad : ¬ Triangle x c d) :
    ∃ᶠ y in 𝓝 x, ‖y-a‖^2 = ‖x-a‖^2 ∧ ‖y-b‖^2 = ‖x-b‖^2 ∧ Triangle y c d := by
  obtain ⟨n,nz,nb,nd⟩ := UniversalStereo.Path.Motion.triangle_plane 0 (b-a) (d-c)
  rw [sub_zero] at nb nd
  have hc : Off n (b-a) := ⟨n,nb,(real_inner_self_pos.mpr nz).ne'⟩
  have nx : ⟪n,x-c⟫_ℝ = 0 := by
    by_contra ne
    exact bad (triangle_of_off ⟨n,nd,ne⟩ cd.symm)
  apply (turn hx.off hc).mono
  rintro y ⟨u,v,neq⟩
  refine ⟨u,v,triangle_of_off ⟨n,nd,?_⟩ cd.symm⟩
  rwa [← sub_add_sub_cancel y x c,inner_add_right,nx,add_zero]

theorem repair_chord (hx : Triangle x a b) (hc : Triangle c a b) :
    ∃ᶠ y in 𝓝 x, ‖y-a‖^2 = ‖x-a‖^2 ∧ ‖y-b‖^2 = ‖x-b‖^2 ∧ ‖y-c‖^2 ≠ ‖x-c‖^2 := by
  apply (turn hx.off hc.off).mono
  rintro y ⟨u,v,neq⟩
  refine ⟨u,v,fun eq => neq ?_⟩
  rw [← sub_sub_sub_cancel_right y c a,← sub_sub_sub_cancel_right x c a,
    norm_sub_sq_real (y-a) (c-a),norm_sub_sq_real (x-a) (c-a),u,real_inner_comm (c-a) (y-a),
    real_inner_comm (c-a) (x-a)] at eq
  rw [← sub_sub_sub_cancel_right y x a,inner_sub_right]
  linarith only [eq]

assert_kernel_only Triangle.flip
assert_kernel_only Triangle.swap
assert_kernel_only Triangle.off
assert_kernel_only triangle_of_off
assert_kernel_only triangle_stays
assert_kernel_only repair_line
assert_kernel_only repair_chord

end
end TetraStereo.Combinatorics.RingBoundary.Flex
