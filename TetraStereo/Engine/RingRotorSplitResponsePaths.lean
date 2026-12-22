import TetraStereo.Engine.RingRotorSplitResponseBundle
import TetraStereo.Engine.RingRotorSplitResponseLawJoint

/-! # The joint random element for the two curves and their fixed-scale readings -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock

variable {ι Ω : Type*} {a b d L : ℝ} {x : ℕ → ℝ} {N : Option ℕ} {C K : ι → ℝ}

abbrev Space (b d : ℝ) (ι : Type*) :=
  Height b d × Slope b d × (ι → ℝ × ℝ × ℝ)

def bundle (b d : ℝ) (C : ι → ℝ) (Y : Observation ι) : Space b d ι :=
  (heightPath b d Y.curve,slopePath b d Y.derivative,obsVector C Y)

theorem observation_regular (ha : 0 ≤ a) (hp : Covers 1 N) (hl : 0 < L)
    (b d : ℝ) (C K : ι → ℝ) (x : ℕ → ℝ) :
    ContinuousOn (observation C K a L N x).curve (Icc b d) ∧
    IntervalIntegrable (observation C K a L N x).derivative volume b d := by
  have hu := unitSlope_height (read_shape a (SplitExit.walk x) N)
    (fun _ ht => positive ha (by simp [SplitExit.walk,SplitExit.word]) hp ht) hl
  simp only [observation,← as_record,fun s => marginal_eq (x := x) (s := s) ha hp]
  exact ⟨fun t _ => (hu.diff t).continuousAt.continuousWithinAt,hu.integrable b d⟩

theorem bundle_tendsto {Y : ℕ → Observation ι} {Z : Observation ι}
    (h : Converges C Y Z) (hb : 0 < b) (hd : b ≤ d) (hc : ∀ i, 0 < C i)
    (hy : ∀ i, ContinuousOn (Y i).curve (Icc b d)) (hz : ContinuousOn Z.curve (Icc b d)) :
    Tendsto (fun n => bundle b d C (Y n)) atTop (𝓝 (bundle b d C Z)) := by
  obtain ⟨hh,hl,hi,hz'⟩ := h.1 b d hb hd
  have ht : Tendsto (fun n => heightPath b d (Y n).curve) atTop
      (𝓝 (heightPath b d Z.curve)) := by
    simp only [heightPath,dif_pos hz]
    apply ((hz.tendsto_restrict_iff_tendstoUniformlyOn hy).mpr hh).congr'
    filter_upwards with n
    rw [dif_pos (hy n)]
  have ht' : Tendsto (fun n => slopePath b d (Y n).derivative) atTop
      (𝓝 (slopePath b d Z.derivative)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply hl.congr'
    filter_upwards with n
    rw [intervalIntegral.integral_of_le hd,L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [slopePath_eq (hi n),slopePath_eq hz'] with t ht₁ ht₂
    rw [Real.dist_eq,ht₁,ht₂]
  exact ht.prodMk_nhds (ht'.prodMk_nhds (vector_tendsto hc h))

variable [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
    {B : ℝ → Ω → ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem bundle_meas {X : Ω → ℕ → ℝ} (ha : 0 ≤ a) (hp : Covers 1 N) (hl : 0 < L)
    (hb : 0 < b) (hd : b ≤ d) (C K : ι → ℝ) (hm : ∀ i, Measurable (fun ω => X ω i)) :
    AEMeasurable (fun ω => bundle b d C (observation C K a L N (X ω))) μ := by
  have he (ω) := observation_regular ha hp hl b d C K (X ω)
  have hu := heightPath_meas (μ := μ) hd (Eventually.of_forall fun ω => (he ω).1)
    (fun t _ => ((SplitExit.record_measurable hm a (t*L) N).log.div_const 2).div_const L)
  have hs := slopePath_meas (μ := μ) hb (Eventually.of_forall fun ω => (he ω).2)
    (marginal_joint L ha hp hm) (Eventually.of_forall fun _ _ _ => rfl)
  exact hu.prodMk (hs.prodMk (responseVector_meas C K L ha hp hm).aemeasurable)

theorem Process.bundle_limit_meas (H : Process μ ℱ B) (hb : 0 < b) (hd : b ≤ d)
    (C K : ι → ℝ) :
    AEMeasurable (fun ω => bundle b d C (limitObs C K (track B ω))) μ := by
  obtain ⟨D,hD,he⟩ := H.mark_joint
  have hu := heightPath_meas (μ := μ) (f := fun ω => Extrema.high (track B ω)) hd
    (H.path.mono fun _ hf t ht => (hf.high_cont (hb.trans_le ht.1)).continuousWithinAt)
    (fun t _ => H.high_meas t)
  have hs := slopePath_meas hb (H.path.mono fun _ hf => mark_int hf b d) hD he
  exact hu.prodMk (hs.prodMk (H.limitVector_meas C K).aemeasurable)

assert_kernel_only bundle_tendsto
assert_kernel_only bundle_meas
assert_kernel_only Process.bundle_limit_meas
end TetraStereo.Engine.RingSaddle.Wiener
