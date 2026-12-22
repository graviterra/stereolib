import TetraStereo.Engine.RingRotorSplitRetroBound

/-! # The molecular retrospective mean and the exact online premium without diffusion limits -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

variable [IsProbabilityMeasure μ]

/-- Direct discrete mean of the first successful prefix. No Brownian input. -/
theorem Online.retro_mean (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    Tendsto (mean μ v (hindsight X a β)) atTop (𝓝 (1/3)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,h⟩ := exists_between (show 0 < min 1 (ε/6) by positivity)
  obtain ⟨hd',hd''⟩ := lt_min_iff.mp h
  have hz := loss_zero K H.nondegenerate (H.rare ha ha' hb hb' hd hd')
  have ht := H.cert_mean ha ha' hb hb'
  filter_upwards [H.retro_bound ha ha' hb hb' hd hd',
    hz.eventually (gt_mem_nhds (show 0 < ε/6 by positivity)),
    ht.eventually (gt_mem_nhds (show (1:ℝ)/2 < 1/2+ε/6 by linarith))] with L hu he hc
  rw [Real.dist_eq,abs_lt]
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  constructor <;> linarith only [h1,h2,hε,hd'',he,hc]

/-- The earlier retrospective prefix has normalized mean 1/6 by the exact pair identity. -/
theorem Online.soonest_mean (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    Tendsto (mean μ v (soonest X a β)) atTop (𝓝 (1/6)) := by
  have hz := ((H.retro_mean ha ha' hb hb').add
    (H.reversed.retro_mean ha ha' hb hb')).sub (H.later_mean ha ha' hb hb')
  rw [show (1:ℝ)/3+1/3-1/2 = 1/6 by norm_num] at hz
  apply hz.congr'
  filter_upwards [H.retro_int ha ha' hb hb',H.reversed.retro_int ha ha' hb hb',
    H.later_int ha ha' hb hb'] with L hi hj hk
  let A := fun ω => (hindsight X a β L ω : ℝ)
  let B := fun ω => (hindsight (-X) a β L ω : ℝ)
  have he (ω : Ω) : (soonest X a β L ω : ℝ) = A ω + B ω - (later X a β L ω : ℝ) := by
    unfold A B soonest later
    rcases le_total (hindsight X a β L ω) (hindsight (-X) a β L ω) with h | h
    · rw [min_eq_left h,max_eq_right h]; ring
    · rw [min_eq_right h,max_eq_left h]; ring
  have hu : Integrable (fun ω => A ω + B ω) μ := hi.add hj
  have hi' : Integrable A μ := hi
  have hj' : Integrable B μ := hj
  simp only [mean,he]
  rw [integral_sub hu hk,integral_add hi' hj']
  unfold A B
  ring

theorem Online.premium_ratio (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    Tendsto (fun L => fee μ (firstCert X a β L) / fee μ (hindsight X a β L))
      atTop (𝓝 (3/2)) := by
  have hh := (H.cert_mean ha ha' hb hb').div (H.retro_mean ha ha' hb hb') (by norm_num)
  rw [show (1:ℝ)/2/(1/3)=3/2 by norm_num] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hv := H.nondegenerate
  unfold mean fee
  rw [Pi.div_apply,div_div_div_cancel_right₀ (by positivity : L^2 ≠ 0),mul_div_mul_left _ _ hv.ne']

/-- The two orientation means, the extreme order statistics and the ratio of
expected frame counts for the calibrated iid molecular clock. -/
theorem retrospective_iid
    (had : ∀ n, Measurable[ℱ (n+1)] (X n)) (hi : iIndepFun X μ)
    (hf : ∀ n, ∀ Y : Ω → ℝ, Measurable[ℱ n] Y → IndepFun Y (X n) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hk : ∀ᵐ ω ∂μ, |X 0 ω| ≤ K) (hz : (∫ ω, X 0 ω ∂μ) = 0)
    (hv : 0 < variance (X 0) μ)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    let v := variance (X 0) μ
    Tendsto (mean μ v (hindsight X a β)) atTop (𝓝 (1/3)) ∧
    Tendsto (mean μ v (hindsight (-X) a β)) atTop (𝓝 (1/3)) ∧
    Tendsto (mean μ v (soonest X a β)) atTop (𝓝 (1/6)) ∧
    Tendsto (mean μ v (later X a β)) atTop (𝓝 (1/2)) ∧
    Tendsto (mean μ v (firstCert X a β)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun L => fee μ (firstCert X a β L) / fee μ (hindsight X a β L))
      atTop (𝓝 (3/2)) := by
  have H := online_iid had hi hf hid hk hz hv
  exact ⟨H.retro_mean ha ha' hb hb', H.reversed.retro_mean ha ha' hb hb',
    H.soonest_mean ha ha' hb hb', H.later_mean ha ha' hb hb', H.cert_mean ha ha' hb hb',
    H.premium_ratio ha ha' hb hb'⟩

assert_kernel_only Online.retro_mean
assert_kernel_only Online.soonest_mean
assert_kernel_only Online.premium_ratio
assert_kernel_only retrospective_iid

end TetraStereo.Engine.RingSaddle.Depth
