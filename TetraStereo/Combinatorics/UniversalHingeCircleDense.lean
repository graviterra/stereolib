import TetraStereo.Combinatorics.UniversalHingeCircle

/-! # Finite avoidance is dense on the intersection circle

A neighborhood in the ambient space can impose arbitrary strict
restrictions. Whenever such a neighborhood contains a fitting point, it
contains a fitting point away from all admissible forbidden planes. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology

theorem circle_radial (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    {x : V} (hx : ‖x-a‖ = r) (hy : ‖x-b‖ = s) :
    ⟪b-a,x-center a b r s⟫_ℝ = 0 ∧ ‖x-center a b r s‖ = height a b r s := by
  obtain ⟨hh,near,_⟩ := height_spec hr hs ab h1 h2 h3
  have dn := norm_pos_iff.mpr (sub_ne_zero.mpr ab.symm)
  have length := norm_sub_sq_real (b-a) (x-a)
  rw [sub_sub_sub_cancel_right,norm_sub_rev b x,hy,hx] at length
  have dot : ⟪b-a,x-a⟫_ℝ = fraction a b r s * ‖b-a‖^2 := by
    unfold fraction
    field_simp
    linarith
  rw [center,← sub_sub]
  constructor
  · rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,dot,sub_self]
  apply (sq_eq_sq₀ (norm_nonneg _) hh.le).mp
  rw [norm_sub_sq_real,hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right,real_inner_comm (b-a) (x-a),dot]
  linarith

theorem circle_frame_at (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    {x : V} (hx : ‖x-a‖ = r) (hy : ‖x-b‖ = s) :
    ∃ F : CircleFrame (b-a), circlePoint a b r s F 0 = x := by
  obtain ⟨ort,len⟩ := circle_radial a b r s hr hs ab h1 h2 h3 hx hy
  have hh := (height_spec hr hs ab h1 h2 h3).1
  let u := (height a b r s)⁻¹ • (x-center a b r s)
  have unit : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),len,inv_mul_cancel₀ hh.ne']
  have perp : ⟪b-a,u⟫_ℝ = 0 := by
    unfold u
    rw [real_inner_smul_right,ort,mul_zero]
  obtain ⟨F,hF⟩ := circleFrame_first (b-a) u (sub_ne_zero.mpr ab.symm) unit perp
  refine ⟨F,?_⟩
  have turn : F.turn 0 = u := by simp [CircleFrame.turn,hF]
  rw [circlePoint,turn]
  unfold u
  rw [smul_inv_smul₀ hh.ne',add_sub_cancel]

theorem circle_avoid_open (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    (bad : List (V × V)) (valid : ∀ q ∈ bad, admissiblePlane a b r s q)
    {x : V} (hx : ‖x-a‖ = r) (hy : ‖x-b‖ = s) {U : Set V} (ho : IsOpen U) (mem : x ∈ U) :
    ∃ y ∈ U, ‖y-a‖ = r ∧ ‖y-b‖ = s ∧ ∀ q ∈ bad, ⟪q.1,y-q.2⟫_ℝ ≠ 0 := by
  classical
  obtain ⟨F,hF⟩ := circle_frame_at a b r s hr hs ab h1 h2 h3 hx hy
  have hh := (height_spec hr hs ab h1 h2 h3).1
  have co : Continuous (circlePoint a b r s F) := by
    unfold circlePoint CircleFrame.turn
    fun_prop (disch := intros; positivity)
  have inf := infinite_of_mem_nhds (0 : ℝ)
    ((ho.preimage co).mem_nhds (show circlePoint a b r s F 0 ∈ U by rwa [hF]))
  let B (q : V × V) := (circleProbe a b r s F q).roots.toFinset
  obtain ⟨t,ok,no⟩ := inf.exists_notMem_finset (bad.toFinset.biUnion B)
  obtain ⟨u,v⟩ := circlePoint_spec hr hs ab h1 h2 h3 F t
  refine ⟨_,ok,u,v,fun q hq eq => no ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨q,List.mem_toFinset.mpr hq,Multiset.mem_toFinset.mpr ?_⟩
  apply (Polynomial.mem_roots (circleProbe_ne F q hh (valid q hq))).mpr
  rw [Polynomial.IsRoot,circleProbe_eval,eq,zero_mul]

assert_kernel_only circle_radial
assert_kernel_only circle_frame_at
assert_kernel_only circle_avoid_open
end
end TetraStereo.Combinatorics.Universal.Hinge
