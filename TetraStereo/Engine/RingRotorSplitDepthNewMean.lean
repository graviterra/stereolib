import TetraStereo.Engine.RingRotorSplitDepthNewRule

/-! # Exact leading mean length and optimality of the online certificate -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

variable [IsProbabilityMeasure μ] {β : ℝ}

theorem Online.cert_upper (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ L in atTop,
      Integrable (fun ω => (firstCert X a β L ω : ℝ)) μ ∧
        2*v*(∫ ω, (firstCert X a β L ω : ℝ) ∂μ) ≤ (L+D+K)^2 + K*(L+D+K) := by
  obtain ⟨D,hd,he⟩ := by_range (Ω := Ω) ha ha' hb hb' K
  refine ⟨D,hd,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with L h hL
  refine H.upper (H.online_cert ha ha' hb' L) (add_pos hL hd) ?_
  filter_upwards [H.toClock.ae_bound] with ω hw
  intro i hi
  exact lt_of_not_ge fun hp => hi.not_ge ((cert_stop X L ha ha' hb' ω).2 i (h X ω hw i hp))

theorem cert_limit (D K : ℝ) :
    Tendsto (fun L : ℝ => ((L+D+K)^2 + K*(L+D+K))/(2*L^2)) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun L : ℝ => (D+K)/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have k : Tendsto (fun L : ℝ => K/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have he := (((h.const_add 1).pow 2).add (k.mul (h.const_add 1))).div_const 2
  simp only [add_zero,one_pow,zero_mul] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with L hl
  field_simp
  ring

theorem Online.cert_mean (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    Tendsto (mean μ v (firstCert X a β)) atTop (𝓝 (1/2)) := by
  obtain ⟨D,_,he⟩ := H.cert_upper ha ha' hb hb'
  apply tendsto_order.mpr
  constructor
  · intro b h
    have hz : Tendsto (fun L => μ.real (failure X a β (firstCert X a β) L)) atTop (𝓝 0) := by
      simp only [no_failure X ha ha' hb',measureReal_empty]
      exact tendsto_const_nhds
    filter_upwards [he,H.reliable_mean ha ha' hb (H.online_cert ha ha' hb') hz h]
      with L hm hg using hg hm.1
  · intro b h
    filter_upwards [he,(cert_limit D K).eventually (gt_mem_nhds h),eventually_gt_atTop 0]
      with L hm hg hL
    apply lt_of_le_of_lt _ hg
    unfold mean
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hm.2 (sq_nonneg L)]

assert_kernel_only Online.cert_mean
end TetraStereo.Engine.RingSaddle.Depth
