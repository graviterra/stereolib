import TetraStereo.Combinatorics.UniversalRingFlexBend

/-!
# An arbitrarily small rigid displacement of an entire fragment

One reflection fixing the moving site at time zero may still flip the
rest of the fragment. Precompose with that very reflection. The resulting
pair tends to the identity on the entire ambient space and still changes
the selected chord, including at an extremum of its length.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set Flex UniversalStereo.Intrinsic.Hinge
open scoped InnerProductSpace

private theorem tilt {u w x : V} (h : ⟪w,x⟫_ℝ ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ⟪u+t • w,x⟫_ℝ ≠ 0 := by
  by_cases z : ⟪u,x⟫_ℝ = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [inner_add_left,real_inner_smul_left,z,zero_add]
    exact mul_ne_zero (show 0 < t from ht).ne' h
  have f : Continuous (fun t : ℝ => ⟪u+t • w,x⟫_ℝ) := by fun_prop
  exact (f.continuousAt.tendsto.eventually_ne (by simpa using z)).filter_mono nhdsWithin_le_nhds

/-- Keep both boundary sites and all internal distances fixed while
changing the distance from a selected site x to a stationary site c. -/
theorem block_turn {x a b c : V} (hx : Triangle x a b) (hc : Triangle c a b) :
    ∃ᶠ f in 𝓝 (id : V → V), f a = a ∧ f b = b ∧
      (∀ y z, ‖f y-f z‖^2 = ‖y-z‖^2) ∧ ‖f x-c‖^2 ≠ ‖x-c‖^2 := by
  obtain ⟨w,wb,wx,wc⟩ := common_normal hx.off hc.off
  obtain ⟨u,nu,ub,ux⟩ := UniversalStereo.Path.Motion.triangle_plane a b x
  let N (t : ℝ) := u + t • w
  let R (t : ℝ) (y : V) := refl (N t) (refl u (y-a)) + a
  have n0 : ⟪N 0,N 0⟫_ℝ ≠ 0 := by simpa [N] using (real_inner_self_pos.mpr nu).ne'
  have cont : ContinuousAt R 0 := by
    apply continuousAt_pi.mpr
    intro y
    have cn : Continuous N := by unfold N; fun_prop
    change ContinuousAt (fun t => refl (N t) (refl u (y-a)) + a) 0
    unfold UniversalStereo.Intrinsic.Hinge.refl
    fun_prop (disch := exact n0)
  have z : R 0 = id := by
    funext y
    simp [R,N,refl_refl]
  have lim : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 id) := by
    simpa only [z] using (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  apply lim.frequently
  apply Eventually.frequently
  filter_upwards [tilt (u := u) wx,tilt (u := u) wc] with t h k
  change ⟪N t,x-a⟫_ℝ ≠ 0 at h
  change ⟪N t,c-a⟫_ℝ ≠ 0 at k
  have nn : N t ≠ 0 := by intro e; exact h (by simp [e])
  have nb : ⟪N t,b-a⟫_ℝ = 0 := by simp [N,inner_add_left,real_inner_smul_left,ub,wb]
  have fa : R t a = a := by simp [R,UniversalStereo.Intrinsic.Hinge.refl]
  have fb : R t b = b := by simp [R,UniversalStereo.Intrinsic.Hinge.refl,ub,nb]
  have iso (y z : V) : ‖R t y-R t z‖^2 = ‖y-z‖^2 := by
    simp only [R,add_sub_add_right_eq_sub,refl_dist,sub_sub_sub_cancel_right]
  refine ⟨fa,fb,iso,fun eq => ?_⟩
  have proj : ⟪c-a,R t x-x⟫_ℝ = 0 := by
    have u' := iso x a
    rw [fa] at u'
    rw [← sub_sub_sub_cancel_right (R t x) c a,← sub_sub_sub_cancel_right x c a,
      norm_sub_sq_real (R t x-a) (c-a),norm_sub_sq_real (x-a) (c-a),u',
      real_inner_comm (c-a) (R t x-a),real_inner_comm (c-a) (x-a)] at eq
    rw [← sub_sub_sub_cancel_right (R t x) x a,inner_sub_right]
    linarith only [eq]
  have fixed : refl u (x-a) = x-a := by simp [UniversalStereo.Intrinsic.Hinge.refl,ux]
  have e : R t x - x = -((2 * ⟪N t,x-a⟫_ℝ / ⟪N t,N t⟫_ℝ) • N t) := by
    unfold R
    rw [fixed]
    unfold UniversalStereo.Intrinsic.Hinge.refl
    abel
  rw [e,inner_neg_right,real_inner_smul_right,real_inner_comm (N t) (c-a),neg_eq_zero] at proj
  exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero h)
    (real_inner_self_pos.mpr nn).ne') k proj

assert_kernel_only block_turn

end TetraStereo.Combinatorics.RingBoundary.Network
