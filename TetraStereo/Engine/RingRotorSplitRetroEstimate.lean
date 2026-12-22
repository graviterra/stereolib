import TetraStereo.Engine.RingRotorSplitRetroFair

/-! # The drawdown approximates each retrospective completion probability -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

structure Band (a β K L δ : ℝ) (N : ℕ) : Prop where
  damping : 0 ≤ a
  strict : a < 1
  positive : 0 < β
  small : β < 1
  scale : 0 < L
  margin : 0 < δ
  noise : a*(exp (-(2*L))*cap a K) ≤ 2*exp (-K)
  up : 4*cap a K*(charge a K N)^2 < β * exp (2*δ)
  down : 4*cap a K*(charge a K N)^2 < (1-β) * exp (2*δ)

theorem eventually_band (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1)
    (hd : 0 < δ) (K : ℝ) :
    ∀ᶠ L in atTop, Band a β K L (δ*L) (checkpoints L) := by
  filter_upwards [smallness ha K,charge_separation a K (cap_ge ha K) hb hd,
    charge_separation a K (cap_ge ha K) (sub_pos.mpr hb') hd,eventually_gt_atTop 0]
    with L hs hu hl hL using ⟨ha,ha',hb,hb',hL,mul_pos hd hL,hs,hu,hl⟩

def saved (V : Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ := if V ω ≤ n then 1 else 0

omit [MeasurableSpace Ω] in
theorem rem_pos (X : ℕ → Ω → ℝ) (L : ℝ) (N : ℕ) (ω : Ω) :
    0 ≤ remainder X L N ω := indicator_nonneg (fun _ _ => zero_le_one) _

variable {N : ℕ}

omit [MeasurableSpace Ω] in
theorem Band.point (B : Band a β K L δ N) {ω : Ω} (hw : ∀ i, |X i ω| ≤ K)
    {n : ℕ} (hn : n ≤ N) (hs : span X n ω < L-δ) :
    -(δ+K+L*remainder X L N ω) ≤
      L * saved (hindsight X a β L) n ω + look X n L (-δ) (N-n) ω ∧
    L * saved (hindsight X a β L) n ω + look X n L δ (N-n) ω ≤
      δ+K+L*remainder X L N ω := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  have hd := B.margin
  have hL := B.scale
  have hk := (abs_nonneg _).trans (hw 0)
  have hr := mul_nonneg hL.le (rem_pos X L (n+j) ω)
  have hm := look_bound hw hs (show |-δ| ≤ δ by simp [abs_of_pos hd]) j
  have hp := look_bound hw hs (show |δ| ≤ δ by simp [abs_of_pos hd]) j
  unfold saved
  split
  · rename_i h
    refine ⟨by linarith only [hm.1,hr],?_⟩
    by_cases hy : look X n L δ j ω < δ-L
    · linarith
    have hh : look X n L δ j ω < δ := lt_of_not_ge fun he => h.not_gt
      (upper_catches B.damping B.strict B.positive B.small hL B.noise hn hw B.up (look_upper hs he))
    rw [look_late hs (show |δ| ≤ δ by simp [abs_of_pos hd]) ⟨le_of_not_gt hy,hh⟩]
    linarith
  · rename_i h
    refine ⟨?_,by linarith only [hp.2,hr]⟩
    by_cases hy : -δ ≤ look X n L (-δ) j ω
    · linarith
    have hh : -δ-L ≤ look X n L (-δ) j ω := by
      obtain ⟨k,⟨hi,hk'⟩,he,hp',_⟩ := look_first X n j L (-δ) ω
      by_contra! ht
      exact h (lower_catches B.damping B.strict B.small hL B.noise hi hk' hw B.down
        (by linarith) hd (by linarith) (fun i h1 h2 => by linarith only [(hp' i h1 h2).2]))
    rw [look_late hs (show |-δ| ≤ δ by simp [abs_of_pos hd]) ⟨hh,lt_of_not_ge hy⟩]
    linarith

variable [IsProbabilityMeasure μ]

theorem saved_int (hv : Measurable V) (n : ℕ) : Integrable (saved V n) μ := by
  apply Integrable.of_bound _ 1
  · exact Eventually.of_forall fun ω => by unfold saved; split <;> simp
  · exact (Measurable.ite (measurableSet_le hv measurable_const)
      (measurable_const (a := (1:ℝ))) measurable_const).aestronglyMeasurable

theorem Online.forecast (H : Online μ ℱ X K v) (B : Band a β K L δ N) {A : Set Ω} {n : ℕ}
    (ha : MeasurableSet[ℱ n] A) (hn : n ≤ N) (hs : ∀ ω ∈ A, span X n ω < L-δ) :
    |L * (∫ ω in A, saved (hindsight X a β L) n ω ∂μ) - (∫ ω in A, draw X n ω ∂μ)| ≤
      (δ+K) * μ.real A + L * (∫ ω, remainder X L N ω ∂μ) := by
  have hm := ℱ.le _ _ ha
  have hi := (saved_int (μ := μ) (retro_meas H.measurable B.damping B.strict B.small L) n).integrableOn
      (s := A)
  have hl : Integrable (remainder X L N) μ :=
    live_int _ _ (stopped_measurable H.measurable _ _ N)
  have he := setIntegral_le_integral hl (Eventually.of_forall (rem_pos X L N)) (s := A)
  have hh : IntegrableOn (fun ω => δ+K+L*remainder X L N ω) A μ :=
    ((integrable_const _).add (hl.const_mul L)).integrableOn
  have hq : (∫ ω in A, δ+K+L*remainder X L N ω ∂μ) ≤
      (δ+K)*μ.real A + L*(∫ ω, remainder X L N ω ∂μ) := by
    rw [integral_add (integrable_const _) (hl.integrableOn.const_mul _),integral_const_mul,
      setIntegral_const,smul_eq_mul,mul_comm (μ.real A)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he B.scale.le)
  refine abs_le.mpr ⟨?_,?_⟩
  · obtain ⟨hj,hj'⟩ := H.look_fair ha hs L (-δ) (N-n)
    have hx := integral_mono_ae hh.neg ((hi.const_mul L).add hj) (by
      filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae H.toClock.ae_bound] with ω ha' hw
      exact (B.point hw hn (hs ω ha')).1)
    simp only [Pi.neg_apply] at hx
    rw [integral_neg,integral_add' (hi.const_mul L) hj,integral_const_mul,hj'] at hx
    exact (neg_le_neg hq).trans hx
  · obtain ⟨hj,hj'⟩ := H.look_fair ha hs L δ (N-n)
    have hx := integral_mono_ae ((hi.const_mul L).add hj) hh (by
      filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae H.toClock.ae_bound] with ω ha' hw
      exact (B.point hw hn (hs ω ha')).2)
    rw [integral_add' (hi.const_mul L) hj,integral_const_mul,hj'] at hx
    exact hx.trans hq

assert_kernel_only Online.forecast

end TetraStereo.Engine.RingSaddle.Depth
