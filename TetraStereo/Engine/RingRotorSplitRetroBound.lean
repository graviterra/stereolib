import TetraStereo.Engine.RingRotorSplitRetroError

/-! # A uniform asymptotic error bound for the actual molecular means -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

variable [IsProbabilityMeasure μ]

theorem Online.retro_bound (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1)
    (hd : 0 < δ) (hd' : δ < 1) :
    ∀ᶠ L in atTop,
    |3*mean μ v (hindsight X a β) L - 2*mean μ v (firstCert X a β) L| ≤
      2*mean μ v (firstCert X a β) L - 1 + 6*δ +
      loss K v (μ.real (early X (L-δ*L) (firstCert X a β L) (checkpoints L))) L := by
  obtain ⟨_,_,ht⟩ := H.cert_upper ha ha' hb hb'
  have hm := (H.cert_mean ha ha' hb hb').eventually
    (ge_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  filter_upwards [ht,H.retro_int ha ha' hb hb',eventually_band ha ha' hb hb' hd K,
    hm,eventually_ge_atTop 1,eventually_ge_atTop K] with L hT hU hB ht' hL hK
  let T := firstCert X a β L
  let W := window X T (L-δ*L) (horizon L)
  have h₀ := zero_lt_one.trans_le hL
  have hr : 0 < L-δ*L := by nlinarith
  have hTc : v * fee μ T ≤ L^2 := by
    rw [← div_le_one (sq_pos_of_pos h₀)]
    exact ht'
  have hv := H.nondegenerate
  have hv' := H.online_cert ha ha' hb' L
  have hn := horizons hL
  have hw : v * fee μ W ≤ L^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hv.le) hTc
    apply integral_mono ((H.window_rule hv' (L-δ*L) (horizon L)).count_int
      (fun ω => (window_cap _ _ _ _ ω).2)) hT.1
    intro ω
    exact Nat.cast_le.mpr (window_cap _ _ _ _ _).1
  have hx := early_window X hv' hT.1 (L-δ*L) hn.1 hn.2.1
  have he := hx.trans (add_le_add le_rfl (horizon_small hv hL hTc))
  exact scaled_error hL H.nonneg hK hv hd hr hw (integral_nonneg fun _ => Nat.cast_nonneg _)
    measureReal_nonneg he (H.window_bill hv' hr hn.1) (H.survival hL)
    (H.balance hB hr hn.2.1 hU hT.1)

theorem loss_zero (K : ℝ) (hv : 0 < v) {P : ℝ → ℝ} (hp : Tendsto P atTop (𝓝 0)) :
    Tendsto (fun L => loss K v (P L) L) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => 1/(v*√L)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.const_mul_atTop hv)
  have h2 : Tendsto (fun L : ℝ => 1/√L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have h3 : Tendsto (fun L : ℝ => (11*K+K^3/v)/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa [loss] using (((hp.const_mul 2).add (h1.const_mul 3)).add
    (h2.const_mul (6*(4+K)^2))).add h3

assert_kernel_only Online.retro_bound
assert_kernel_only loss_zero

end TetraStereo.Engine.RingSaddle.Depth
