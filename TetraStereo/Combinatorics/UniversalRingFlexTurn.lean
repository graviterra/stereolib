import TetraStereo.Combinatorics.UniversalMolSpatialParityPlane

/-! # Exact local motion about two fixed neighbours

A reflection whose normal is nearly perpendicular to the moving radius
performs an arbitrarily small crankshaft move. It can change the projection
onto any direction off the axis, including at a stationary distance.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open UniversalStereo.Intrinsic.Hinge

/-- A linear functional separating the radius from the hinge axis. -/
def Off (x b : V) := ∃ w : V, ⟪w,b⟫_ℝ = 0 ∧ ⟪w,x⟫_ℝ ≠ 0

theorem common_normal {x b c : V} (hx : Off x b) (hc : Off c b) :
    ∃ w : V, ⟪w,b⟫_ℝ = 0 ∧ ⟪w,x⟫_ℝ ≠ 0 ∧ ⟪w,c⟫_ℝ ≠ 0 := by
  obtain ⟨v,vb,vx⟩ := hx
  obtain ⟨w,wb,wc⟩ := hc
  by_cases vc : ⟪v,c⟫_ℝ = 0
  · by_cases wx : ⟪w,x⟫_ℝ = 0
    · exact ⟨v+w,by simp [inner_add_left,vb,wb],by simp [inner_add_left,wx,vx],
        by simp [inner_add_left,vc,wc]⟩
    exact ⟨w,wb,wx,wc⟩
  exact ⟨v,vb,vx,vc⟩

private theorem tilt_ne {u w x : V} (h : ⟪w,x⟫_ℝ ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ⟪u+t • w,x⟫_ℝ ≠ 0 := by
  by_cases z : ⟪u,x⟫_ℝ = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [inner_add_left,real_inner_smul_left,z,zero_add]
    exact mul_ne_zero (show 0 < t from ht).ne' h
  have f : Continuous (fun t : ℝ => ⟪u+t • w,x⟫_ℝ) := by fun_prop
  exact (f.continuousAt.tendsto.eventually_ne (by simpa using z)).filter_mono nhdsWithin_le_nhds

theorem turn {x a b c : V} (hx : Off (x-a) (b-a)) (hc : Off c (b-a)) :
    ∃ᶠ y in 𝓝 x, ‖y-a‖^2 = ‖x-a‖^2 ∧ ‖y-b‖^2 = ‖x-b‖^2 ∧ ⟪c,y-x⟫_ℝ ≠ 0 := by
  obtain ⟨w,wb,wx,wc⟩ := common_normal hx hc
  obtain ⟨u,nu,ub,ux⟩ := UniversalStereo.Path.Motion.triangle_plane a b x
  let N (t : ℝ) := u + t • w
  let f (t : ℝ) := UniversalStereo.Intrinsic.Hinge.refl (N t) (x-a) + a
  have n0 : ⟪N 0,N 0⟫_ℝ ≠ 0 := by simpa [N] using (real_inner_self_pos.mpr nu).ne'
  have cont : ContinuousAt f 0 := by
    have cn : Continuous N := by unfold N; fun_prop
    unfold f UniversalStereo.Intrinsic.Hinge.refl
    fun_prop (disch := exact n0)
  have lim : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have z : f 0 = x := by simp [f,N,UniversalStereo.Intrinsic.Hinge.refl,ux]
    simpa only [z] using (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  apply lim.frequently
  apply Eventually.frequently
  filter_upwards [tilt_ne (u := u) wx,tilt_ne (u := u) wc] with t h k
  change ⟪N t,x-a⟫_ℝ ≠ 0 at h
  change ⟪N t,c⟫_ℝ ≠ 0 at k
  have nn : N t ≠ 0 := by intro z; exact h (by simp [z])
  have nb : ⟪N t,b-a⟫_ℝ = 0 := by simp [N,inner_add_left,real_inner_smul_left,ub,wb]
  have rb : UniversalStereo.Intrinsic.Hinge.refl (N t) (b-a) = b-a := by simp [UniversalStereo.Intrinsic.Hinge.refl,nb]
  have r0 : UniversalStereo.Intrinsic.Hinge.refl (N t) 0 = 0 := by simp [UniversalStereo.Intrinsic.Hinge.refl]
  refine ⟨?_,?_,?_⟩
  · simpa only [f,add_sub_cancel_right,r0,sub_zero] using refl_dist (N t) (x-a) 0
  · have eq := refl_dist (N t) (x-a) (b-a)
    rw [rb,sub_sub_sub_cancel_right] at eq
    unfold f
    rwa [add_sub_assoc,← neg_sub b a,← sub_eq_add_neg]
  · have e : f t - x = -((2 * ⟪N t,x-a⟫_ℝ / ⟪N t,N t⟫_ℝ) • N t) := by
      unfold f UniversalStereo.Intrinsic.Hinge.refl
      abel
    rw [e,inner_neg_right,real_inner_smul_right,real_inner_comm (N t) c,neg_ne_zero]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero h)
      (real_inner_self_pos.mpr nn).ne') k

assert_kernel_only common_normal
assert_kernel_only turn

end
end TetraStereo.Combinatorics.RingBoundary.Flex
