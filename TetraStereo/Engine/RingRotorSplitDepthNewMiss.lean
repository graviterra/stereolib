import TetraStereo.Engine.RingRotorSplitDepthNewPrecision

/-! # Reliability forces near-completion of the walk's range -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

variable {c β : ℝ} {W : ℝ → Ω → ℕ} {e : ℝ → Ω → ℕ → ℝ}

def miss (X : ℕ → Ω → ℝ) (e : ℝ → Ω → ℕ → ℝ) (a β : ℝ)
    (W : ℝ → Ω → ℕ) (L : ℝ) :=
  {ω | prefixJ a (fun i => X i ω) (e L ω) (W L ω) <
    β * fullJ a (fun i => X i ω) (e L ω)}

theorem charge_separation (a K : ℝ) (hc : 1 ≤ c) (hb : 0 < β) (hd : 0 < δ) :
    ∀ᶠ L in atTop, (4*c) * (charge a K (checkpoints L))^2 < β * exp (2*(δ*L)) := by
  let D := log (4*c) + 2*log (3*envelope a K+1) - log β
  have hlog : Tendsto (fun L => log L / L) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hD : Tendsto (fun L : ℝ => D/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto (fun L => 6*(log L/L)+D/L) atTop (𝓝 0) := by
    simpa using (hlog.const_mul 6).add hD
  filter_upwards [hu.eventually (Iio_mem_nhds (show 0 < 2*δ by positivity)),
    eventually_ge_atTop 1] with L h hL
  have hp := zero_lt_one.trans_le hL
  have hq := zero_lt_one.trans (charge_gt a K (checkpoints L))
  have hcp := zero_lt_one.trans_le hc
  change 6*(log L/L)+D/L < 2*δ at h
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ hp] at h
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hb.ne' (exp_pos _).ne',log_exp,log_pow,Nat.cast_ofNat]
  unfold D at h
  unfold checkpoints
  linarith only [h,charge_log a K hL]

theorem fail_compare {p t m Q : ℝ} (hu : p ≤ 4*m*exp (2*(h-δ)))
    (hl : exp (2*h) ≤ Q*(c*t)) (hm : m ≤ Q) (hq : 0 < Q) (hc : 0 < c)
    (hb : 0 < β) (hs : 4*c*Q^2 < β*exp (2*δ)) : p < β*t := by
  have hz := mul_lt_mul_of_pos_right hs (exp_pos (2*(h-δ)))
  rw [mul_assoc β,← exp_add,show 2*δ+2*(h-δ) = 2*h by ring] at hz
  have hw := mul_le_mul_of_nonneg_right hm (exp_pos (2*(h-δ))).le
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ Q*c by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ Q*c by positivity),
    mul_le_mul_of_nonneg_left hw (show 0 ≤ 4*Q*c by positivity),hz,
    mul_le_mul_of_nonneg_left hl hb.le]

def NoiseBound (μ : Measure Ω) (e : ℝ → Ω → ℕ → ℝ) (c : ℝ) :=
  ∀ᶠ L in atTop, ∀ᵐ ω ∂μ, (∀ i, 0 < e L ω i) ∧ (∀ i, e L ω i ≤ c*exp (-(2*L)))

theorem Online.caught (H : Online μ ℱ X K v) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hc : 1 ≤ c) (hb : 0 < β) (hs : NoiseBound μ e c) (W : ℝ → Ω → ℕ) :
    Caught μ X W (miss X e a β W) := by
  intro d hd
  filter_upwards [hs,charge_separation a K hc hb hd,eventually_gt_atTop 0] with L he hq hL
  intro h _
  filter_upwards [he,H.toClock.ae_bound] with ω hw hx
  intro hm hu
  have hh : ∀ j ≤ W L ω, walk (fun i => X i ω) j ≤ h-d*L :=
    fun j hj => (inside (X := X) ω hj).2.trans hm.2.1
  have hle : (W L ω : ℝ) ≤ charge a K (checkpoints L) := by
    have hn : (W L ω : ℝ) ≤ checkpoints L := by exact_mod_cast hm.1
    unfold charge
    nlinarith only [hn,envelope_one a K,mul_le_mul_of_nonneg_left
      (envelope_one a K) (Nat.cast_nonneg (α := ℝ) (checkpoints L))]
  exact fail_compare (prefix_upper ha ha' hw.1 hh)
    (full_after_exit ha hL hw.1 hc hw.2 hx hu) hle
    (zero_lt_one.trans (charge_gt _ _ _)) (zero_lt_one.trans_le hc) hb hq

variable [IsProbabilityMeasure μ]

theorem Online.reliable_molecular (H : Online μ ℱ X K v) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hc : 1 ≤ c) (hb : 0 < β) (hs : NoiseBound μ e c) (hw : ∀ L, Rule ℱ (W L))
    (he : Tendsto (fun L => μ.real (miss X e a β W L)) atTop (𝓝 0))
    {b : ℝ} (hb' : b < 1/2) : ∀ᶠ L in atTop, b < units μ v W L :=
  H.reliable hw (H.caught ha ha' hc hb hs W) he hb'

assert_kernel_only Online.caught
assert_kernel_only Online.reliable_molecular
end TetraStereo.Engine.RingSaddle.Depth
