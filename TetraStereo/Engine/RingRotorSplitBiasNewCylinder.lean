import TetraStereo.Engine.RingRotorSplitBiasNewSlices

/-! # The exact change of law at arbitrary deterministic sample times -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

variable [IsProbabilityMeasure μ]

theorem Process.drift_map (P : Process μ ℱ B)
    {S : Finset ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hS : ∀ u ∈ S, u ∈ Icc 0 s) (k : ℝ) :
    μ.map (sampleTimes (drift B k) (insert s S) t) =
      ((μ.map (sampleTimes (drift B k) S s)).prod
        ((gaussianReal 0 (t-s).toNNReal).withDensity (density k (t-s)))).map (extendSlice s) := by
  let F := sampleTimes (drift B k) S s
  let Y := fun ω => B t ω - B s ω
  let D := fun x : ℝ => k*(t-s)+x
  let J := fun ω => (F ω,D (Y ω))
  have hF : Measurable[ℱ s] F := sampleTimes_meas hs hS (P.drift_adapted k)
  have hFm : Measurable F := hF.mono (ℱ.le _) le_rfl
  have hY : Measurable Y := (P.meas (hs.trans hst)).sub (P.meas hs)
  have hD : Measurable D := measurable_const.add measurable_id
  have hJ : Measurable J := hFm.prodMk (hD.comp hY)
  have hprod : μ.map J = (μ.map F).prod ((gaussianReal 0 (t-s).toNNReal).withDensity
      (density k (t-s))) := by
    rw [← gaussian_drift k (sub_nonneg.mpr hst),← P.increments s t hs hst,Measure.map_map hD hY]
    exact (indepFun_iff_map_prod_eq_prod_map_map hFm.aemeasurable
      (hD.comp hY).aemeasurable).mp ((P.indep_past hs hst hF).comp measurable_id hD)
  have hx : sampleTimes (drift B k) (insert s S) t = extendSlice s ∘ J := by
    funext ω
    refine Prod.ext ?_ ?_
    · funext u
      by_cases hu : u = s <;> simp [Function.comp,extendSlice,J,F,sampleTimes,hu]
    · change k*t + B t ω = k*s + B s ω + (k*(t-s) + (B t ω - B s ω))
      ring
  rw [hx,← Measure.map_map (extendSlice_meas _) hJ,hprod]

theorem Process.drift_finite (P : Process μ ℱ B)
    (S : Finset ℝ) (ht : 0 ≤ t) (hS : ∀ u ∈ S, u ∈ Icc 0 t) (k : ℝ) :
    μ.map (sampleTimes (drift B k) S t) = (weighted B k t μ).map (sampleTimes B S t) := by
  induction S using Finset.induction_on_max generalizing t with
  | h0 =>
    let h := fun x : ℝ => ((0 : ℝ → ℝ),x)
    let D := fun x : ℝ => k*t+x
    have hh : Measurable h := measurable_const.prodMk measurable_id
    have hd : Measurable D := measurable_const.add measurable_id
    have h1 : sampleTimes (drift B k) ∅ t = h ∘ (D ∘ B t) := by
      funext ω
      simp [sampleTimes,Function.comp,drift,h,D,Pi.zero_def]
    have h2 : sampleTimes B ∅ t = h ∘ B t := by
      funext ω
      simp [sampleTimes,Function.comp,h,Pi.zero_def]
    unfold weighted
    rw [h1,h2,← Measure.map_map hh (hd.comp (P.meas ht)),← Measure.map_map hd (P.meas ht),
      ← Measure.map_map hh (P.meas ht),density_map μ (P.meas ht) (measurable_density ..),
      P.gaussian ht, gaussian_drift k ht]
  | step s S h ih =>
    simp only [Finset.forall_mem_insert] at hS
    have h' : ∀ u ∈ S, u ∈ Icc 0 s := fun u hu => ⟨(hS.2 u hu).1,(h u hu).le⟩
    rw [P.drift_map hS.1.1 hS.1.2 h',P.weighted_map hS.1.1 hS.1.2 h',ih hS.1.1 h']

assert_kernel_only Process.drift_finite
end TetraStereo.Engine.RingSaddle.Wiener
