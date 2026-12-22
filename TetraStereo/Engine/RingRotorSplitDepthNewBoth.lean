import TetraStereo.Engine.RingRotorSplitDepthNewPair

/-! # Waiting for both certificates costs no extra time to leading order -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

variable [IsProbabilityMeasure μ] {β : ℝ}

theorem Online.both_upper (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ L in atTop,
      Integrable (fun ω => (both X a β L ω : ℝ)) μ ∧
        2*v*(∫ ω, (both X a β L ω : ℝ) ∂μ) ≤ (L+D+K)^2 + K*(L+D+K) := by
  obtain ⟨D,hd,he⟩ := by_range (Ω := Ω) ha ha' hb hb' K
  refine ⟨D,hd,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with L h hL
  refine H.upper (H.both_rule ha ha' hb' L) (add_pos hL hd) ?_
  filter_upwards [H.toClock.ae_bound,H.reversed.toClock.ae_bound] with ω hw hw'
  intro i hi
  apply lt_of_not_ge
  intro hp
  have hp' : L+D ≤ span (-X) i ω := by rw [neg_span]; exact hp
  exact hi.not_ge (max_le ((cert_stop X L ha ha' hb' ω).2 i (h X ω hw i hp))
    ((cert_stop (-X) L ha ha' hb' ω).2 i (h (-X) ω hw' i hp')))

theorem Online.both_mean (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    Tendsto (mean μ v (both X a β)) atTop (𝓝 (1/2)) := by
  obtain ⟨D,_,he⟩ := H.both_upper ha ha' hb hb'
  apply tendsto_order.mpr
  constructor
  · intro b h
    obtain ⟨_,_,he'⟩ := H.cert_upper ha ha' hb hb'
    filter_upwards [he,he',(H.cert_mean ha ha' hb hb').eventually (Ioi_mem_nhds h)]
      with L hm hn hg
    apply lt_of_lt_of_le hg
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (integral_mono hn.1 hm.1 ?_)
      H.nondegenerate.le) (sq_nonneg L)
    exact fun ω => Nat.cast_le.mpr (le_max_left _ _)
  · intro b h
    filter_upwards [he,(cert_limit D K).eventually (gt_mem_nhds h),eventually_gt_atTop 0]
      with L hm hg hL
    apply lt_of_le_of_lt _ hg
    unfold mean
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hm.2 (sq_nonneg L)]

theorem Online.later_int (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    ∀ᶠ L in atTop, Integrable (fun ω => (later X a β L ω : ℝ)) μ := by
  obtain ⟨_,_,he⟩ := H.both_upper ha ha' hb hb'
  filter_upwards [he] with L hm
  have hx := retro_meas H.measurable ha ha' hb' L
  have hy := retro_meas H.reversed.measurable ha ha' hb' L
  have hz : Measurable (fun ω => (later X a β L ω : ℝ)) :=
    (measurable_from_nat (f := fun i : ℕ => (i:ℝ))).comp (hx.max hy)
  refine hm.1.mono' hz.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (max_le_max (retro_le X L ha ha' hb' ω) (retro_le (-X) L ha ha' hb' ω))

assert_kernel_only Online.both_mean
assert_kernel_only Online.later_int
end TetraStereo.Engine.RingSaddle.Depth
