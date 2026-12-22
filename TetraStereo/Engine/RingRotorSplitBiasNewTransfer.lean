import TetraStereo.Engine.RingRotorSplitBiasNewDelay
import TetraStereo.Engine.RingRotorSplitBiasNewDecision
import TetraStereo.Engine.RingRotorSplitResponseTopology
import TetraStereo.Engine.RingRotorSplitResponseLawGains

/-!
# Transfer of the sign decision to the noisy precision of a finite or infinite record

The schedule law may vary with scale. Its interpolated log clock converges
weakly to a drifted Brownian motion, with no coupling to that motion required.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock BrownianPath SplitTime
variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
   [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v k c : ℝ}
   {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
   {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance biasTransferMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance biasTransferBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem Process.drift_decision_point (P : Process ν ℱ B) (ha : 0 ≤ a) (hc : 0 < c)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hu : Interpolates X U L v)
    (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = drift B k t ω) :
    ∀ᵐ ω ∂ν, ∀ r : ℕ → ℕ, Tendsto r atTop atTop → ∀ w : ℕ → Ω,
      Tendsto (fun i => U (r i) (w i)) atTop (𝓝 (Z ω)) →
      ∀ᶠ i in atTop, 2 < factorGain X L N a 2 c (r i) (w i) ↔
        P.pathAt k ω ∈ finishUp atTime c := by
  have hf := ae_of_ae_map (P.pathAt_meas k).aemeasurable (P.drift_path k)
  have hd := ae_of_ae_map (P.pathAt_meas k).aemeasurable (P.drift_delay k hc)
  filter_upwards [hf,hd,hz] with ω hw hδ he
  intro r hr w ht
  let f := track atTime (P.pathAt k ω)
  have hw' : Extrema.Path f := hw
  have h := on_nodes (f := f) hu hv hl hs hr he ht
  have hn' : Long (N ∘ r) (L ∘ r) v := fun T hT => hr.eventually (hn _ hT)
  obtain ⟨p,q,hW⟩ := window_exists hw' hc hδ
  have hG : Tendsto (fun i => factorGain X L N a 2 c (r i) (w i)) atTop
      (𝓝 (1 + (2^2-1)*Extrema.mark f c)) := (h.fixed hw' ha hc hn' hW).2 _ (by norm_num)
  change ∀ᶠ i in atTop, 2 < factorGain X L N a 2 c (r i) (w i) ↔ Extrema.mark f c = 1
  rcases Extrema.mark_cases f c with hm|hm
  · rw [hm,mul_zero,add_zero] at hG
    filter_upwards [hG.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with i hi
    exact iff_of_false hi.not_gt (by simp [hm])
  · rw [hm] at hG
    filter_upwards [hG.eventually (lt_mem_nhds (by norm_num : (2:ℝ) < 1+(2^2-1)*1))] with i hi
    exact iff_of_true hi hm

/-- Under either nonzero drift, the wrong-sign event for the bit
(gain greater than two) tends to the optimal error at the absolute drift. -/
theorem Process.drift_sign_transfer [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Process ν ℱ B) (ha : 0 ≤ a) (hc : 0 < c) (hk : k ≠ 0)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hu : Interpolates X U L v)
    (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = drift B k t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => X n ω i)) :
    let E := fun n => {ω | 2 < factorGain X L N a 2 c n ω}
    Tendsto (fun n => μ.real (if 0 < k then (E n)ᶜ else E n))
      atTop (𝓝 (signError (2 * |k| * c))) := by
  intro E
  have he (n) : MeasurableSet (E n) :=
    measurableSet_lt measurable_const (factorGain_meas hX L N a 2 c n)
  have hu' := P.canonical.up_meas c
  have ht := decision_limit hm hm' hLaw he ((P.pathAt_meas k) hu')
    (P.drift_decision_point ha hc hv hl hs hn hu hz)
  have hpre : ν.real (P.pathAt k ⁻¹' finishUp atTime c) = (P.law k).real (finishUp atTime c) := by
    rw [measureReal_def,measureReal_def,law,Measure.map_apply (P.pathAt_meas _) hu']
  rw [hpre] at ht
  rcases hk.lt_or_gt with h|h
  · have ht' := P.drift_up hc (neg_ne_zero.mpr hk)
    rw [neg_neg] at ht'
    rw [ht'] at ht
    simpa only [if_neg h.not_gt,abs_of_neg h] using ht
  · have ht' := P.drift_up hc (neg_ne_zero.mpr hk)
    rw [neg_neg,mul_neg,neg_mul,signError_reflect
      (mul_ne_zero (mul_ne_zero two_ne_zero hk) hc.ne')] at ht'
    rw [ht'] at ht
    simp only [if_pos h,abs_of_pos h,fun n => probReal_compl_eq_one_sub (μ := μ) (he n)]
    simpa only [sub_sub_cancel] using ht.const_sub 1

assert_kernel_only Process.drift_sign_transfer
end TetraStereo.Engine.RingSaddle.Wiener
