import TetraStereo.Engine.RingRotorSplitDepthNewTransfer
import TetraStereo.Engine.RingRotorSplitWienerMaximum

/-! # What remains of the retrospective mean after direct online control

Only a weak limit remains to be supplied. The argument requires no
uniform-integrability hypothesis, joint coupling, or moment convergence
of the stopped schedules.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ : ℝ} {V : Ω → ℕ}

open Wiener
variable [IsProbabilityMeasure μ] {β : ℝ} {B : ℝ → Ω → ℝ} {ℋ : Filtration ℝ m}

def normalizedTime (v : ℝ) (W : ℝ → Ω → ℕ) (L : ℝ) (ω : Ω) :=
  v * (W L ω : ℝ) / L^2

def normalizedPair (X : ℕ → Ω → ℝ) (a β v L : ℝ) (ω : Ω) :=
  (normalizedTime v (hindsight X a β) L ω,normalizedTime v (firstCert X a β) L ω)

theorem Online.retro_int (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) :
    ∀ᶠ L in atTop, Integrable (fun ω => (hindsight X a β L ω : ℝ)) μ := by
  obtain ⟨_,_,he⟩ := H.cert_upper ha ha' hb hb'
  filter_upwards [he] with L hm
  have hz : Measurable (fun ω => (hindsight X a β L ω : ℝ)) :=
    (measurable_from_nat (f := fun i : ℕ => (i:ℝ))).comp (retro_meas H.measurable ha ha' hb' L)
  refine hm.1.mono' hz.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (retro_le X L ha ha' hb' ω)

theorem Online.retro_transfer (H : Online μ ℱ X K v)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < β) (hb' : β < 1) (P : Process μ ℋ B)
    (hw : TendstoInDistribution (normalizedPair X a β v) atTop
      (fun ω => (unitMaximumTime B ω,time B 1 ω)) μ) :
    Tendsto (mean μ v (hindsight X a β)) atTop (𝓝 (1/3)) := by
  let F := normalizedTime v (hindsight X a β)
  let T := normalizedTime v (firstCert X a β)
  let G := fun L ω => T L ω - F L ω
  let f := unitMaximumTime B
  let g := fun ω => time B 1 ω - f ω
  have hF : TendstoInDistribution F atTop f μ := hw.continuous_comp continuous_fst
  have hG : TendstoInDistribution G atTop g μ :=
    hw.continuous_comp (continuous_snd.sub continuous_fst)
  obtain ⟨hf,he⟩ := P.maximum_duration
  have ht := (P.range_square zero_le_one).1
  have hg : Integrable g μ := ht.sub hf
  have hv := H.nondegenerate
  have hi : ∀ᶠ L in atTop, Integrable (F L) μ ∧ ∀ ω, 0 ≤ F L ω := by
    filter_upwards [H.retro_int ha ha' hb hb'] with L h
    exact ⟨(h.const_mul v).div_const _,fun ω => div_nonneg
      (mul_nonneg hv.le (Nat.cast_nonneg _)) (sq_nonneg _)⟩
  obtain ⟨_,_,hu⟩ := H.cert_upper ha ha' hb hb'
  have hj : ∀ᶠ L in atTop, Integrable (G L) μ ∧ ∀ ω, 0 ≤ G L ω := by
    filter_upwards [hi,hu] with L h h'
    refine ⟨((h'.1.const_mul v).div_const _).sub h.1,fun ω => sub_nonneg.mpr ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (retro_le X L ha ha' hb' ω)) hv.le) (sq_nonneg _)
  have hz : Tendsto (fun L => (∫ ω, F L ω ∂μ) + ∫ ω, G L ω ∂μ) atTop
      (𝓝 ((∫ ω, f ω ∂μ) + ∫ ω, g ω ∂μ)) := by
    unfold g
    rw [integral_sub ht hf,add_sub_cancel,P.duration zero_lt_one,one_pow]
    apply (H.cert_mean ha ha' hb hb').congr'
    filter_upwards [hi,hu] with L h h'
    have hh : Integrable (T L) μ := (h'.1.const_mul v).div_const _
    unfold G
    rw [integral_sub hh h.1,add_sub_cancel]
    simp only [T,normalizedTime,mean,integral_div,integral_const_mul]
  have hm := weak_budget hF hG hf hg hi hj hz
  unfold f at hm
  rw [he] at hm
  simpa only [F,normalizedTime,mean,integral_div,integral_const_mul] using hm

assert_kernel_only Online.retro_transfer
end TetraStereo.Engine.RingSaddle.Depth
