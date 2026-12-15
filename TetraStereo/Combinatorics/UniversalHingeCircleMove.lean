import TetraStereo.Combinatorics.UniversalHingeCircleDense

/-! # A continuous local placement rule for two moving anchors

Project the initial radial displacement into the new normal plane and
normalize it. Near a strict triangle this projection stays nonzero, and
the rule returns the original site when the two anchors do not move. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology

def radialProjection (v d : V) := v - (⟪d,v⟫_ℝ / ‖d‖^2) • d

theorem radialProjection_orth (v d : V) (hd : d ≠ 0) :
    ⟪d,radialProjection v d⟫_ℝ = 0 := by
  rw [radialProjection,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)),
    sub_self]

def move (x a b : V) (r s : ℝ) (z : V × V) :=
  let w := radialProjection (x-center a b r s) (z.2-z.1)
  center z.1 z.2 r s + height z.1 z.2 r s • (‖w‖⁻¹ • w)

theorem move_places (x a b : V) (r s : ℝ) (z : V × V)
    (hr : 0 < r) (hs : 0 < s) (ab : z.1 ≠ z.2)
    (h1 : r < s + ‖z.1-z.2‖) (h2 : s < r + ‖z.1-z.2‖) (h3 : ‖z.1-z.2‖ < r+s)
    (nz : radialProjection (x-center a b r s) (z.2-z.1) ≠ 0) :
    ‖move x a b r s z-z.1‖ = r ∧ ‖move x a b r s z-z.2‖ = s := by
  let w := radialProjection (x-center a b r s) (z.2-z.1)
  have unit : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  have perp : ⟪z.2-z.1,‖w‖⁻¹ • w⟫_ℝ = 0 := by
    rw [real_inner_smul_right,radialProjection_orth _ _ (sub_ne_zero.mpr ab.symm),mul_zero]
  obtain ⟨F,e⟩ := circleFrame_first _ _ (sub_ne_zero.mpr ab.symm) unit perp
  have eq : circlePoint z.1 z.2 r s F 0 = move x a b r s z := by
    rw [circlePoint,show F.turn 0 = ‖w‖⁻¹ • w from by simp [CircleFrame.turn,e]]
    rfl
  rw [← eq]
  exact circlePoint_spec hr hs ab h1 h2 h3 F 0

theorem move_spec (a b : V) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    {x : V} (hx : ‖x-a‖ = r) (hy : ‖x-b‖ = s) :
    move x a b r s (a,b) = x ∧ ContinuousAt (move x a b r s) (a,b) ∧
      ∀ᶠ z : V × V in 𝓝 (a,b), ‖move x a b r s z-z.1‖ = r ∧ ‖move x a b r s z-z.2‖ = s := by
  obtain ⟨ort,len⟩ := circle_radial a b r s hr hs ab h1 h2 h3 hx hy
  have hh := (height_spec hr hs ab h1 h2 h3).1
  have dn := norm_pos_iff.mpr (sub_ne_zero.mpr ab.symm)
  let W : V × V → V := fun z => radialProjection (x-center a b r s) (z.2-z.1)
  have seed : W (a,b) = x-center a b r s := by simp [W,radialProjection,ort]
  have nz : W (a,b) ≠ 0 := by
    rw [seed,← norm_ne_zero_iff,len]
    exact hh.ne'
  have cw : ContinuousAt W (a,b) := by
    unfold W radialProjection
    fun_prop (disch := simp only; positivity)
  refine ⟨?_,?_,?_⟩
  · change center a b r s + height a b r s • (‖W (a,b)‖⁻¹ • W (a,b)) = x
    rw [seed,len,smul_inv_smul₀ hh.ne',add_sub_cancel]
  · change ContinuousAt (fun z => center z.1 z.2 r s + height z.1 z.2 r s •
      (‖W z‖⁻¹ • W z)) (a,b)
    have unit : ContinuousAt (fun z => ‖W z‖⁻¹ • W z) (a,b) :=
      (cw.norm.inv₀ (norm_ne_zero_iff.mpr nz)).smul cw
    unfold center height fraction
    fun_prop (disch := simp only; positivity)
  have dist : ContinuousAt (fun z : V × V => ‖z.1-z.2‖) (a,b) := by fun_prop
  have p1 : ∀ᶠ z : V × V in 𝓝 (a,b), r-s < ‖z.1-z.2‖ :=
    dist.eventually (lt_mem_nhds (show r-s < ‖a-b‖ by linarith))
  have p2 : ∀ᶠ z : V × V in 𝓝 (a,b), s-r < ‖z.1-z.2‖ :=
    dist.eventually (lt_mem_nhds (show s-r < ‖a-b‖ by linarith))
  have p3 : ∀ᶠ z : V × V in 𝓝 (a,b), ‖z.1-z.2‖ < r+s :=
    dist.eventually (gt_mem_nhds h3)
  filter_upwards [p1,p2,p3,cw.eventually_ne nz] with z h g f w
  apply move_places x a b r s z hr hs _ (by linarith) (by linarith) f w
  intro e
  rw [e,sub_self,norm_zero] at h g
  linarith

assert_kernel_only radialProjection_orth
assert_kernel_only move_places
assert_kernel_only move_spec
end
end TetraStereo.Combinatorics.Universal.Hinge
