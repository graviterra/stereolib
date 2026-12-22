import TetraStereo.Engine.RingRotorSplitSwitchLikelihood
import TetraStereo.Engine.RingRotorSplitPoissonBiasModel

/-! # A measurable density on the upper record experiment -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Classical
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {E : Set Ω} {c d k : ℝ}

open Clock
variable [IsProbabilityMeasure μ] {C : ℝ}

theorem Process.tilt_density (P : Process μ ℱ B) (hc : 0 < C) (hk : k ≠ 0) :
    ∃ g : Ω → ℝ, Measurable[curveData B C] g ∧ Integrable g μ ∧
      (∀ᵐ ω ∂μ, 0 < g ω ∧ g ω = rangeFactor |k| C *
        (∏' r : Extrema.turns (track B ω) 0 C, rangeFactor |k| r) *
          exp (k * location B C ω)) ∧
      ∀ A : Set Ω, MeasurableSet[curveData B C] A →
        (stoppedTilt B k C μ).real A = ∫ ω in A, g ω ∂μ := by
  have hs : 0 < k^2/2 := by positivity
  obtain ⟨V,hV,hV'⟩ := P.read_location hc
  let f := fun ω => lap (rates C (ranges B C) ω) (k^2/2) * exp (k * V ω)
  have hf : Measurable[switchData B C] f :=
    ((lap_rates_meas C hs).comp (P.data_restart hc).meas).mul (measurable_const.mul hV).exp
  obtain ⟨G,_,hG,he⟩ := P.common_event
  let i : G → Ω := Subtype.val
  have hm : StronglyMeasurable[MeasurableSpace.comap i (switchData B C)] (f ∘ i) :=
    hf.stronglyMeasurable.comp_measurable (comap_measurable i)
  rw [show MeasurableSpace.comap i (switchData B C) = _ from (he C hc).symm] at hm
  have aux : ∃ g : Ω → ℝ, StronglyMeasurable[curveData B C] g ∧ f ∘ i = g ∘ i := by
    letI : MeasurableSpace Ω := curveData B C
    exact hm.exists_eq_measurable_comp
  obtain ⟨g,hg,hfg⟩ := aux
  have ha : ∀ᵐ ω ∂μ, g ω = lap (rates C (ranges B C) ω) (k^2/2) * exp (k * location B C ω) := by
    filter_upwards [hG,hV'] with ω hw hv
    rw [hv]
    exact (congrFun hfg ⟨ω,hw⟩).symm
  have ht (A : Set Ω) (hA : MeasurableSet[curveData B C] A) :
      (stoppedTilt B k C μ).real A = ∫ ω in A, g ω ∂μ := by
    rw [P.tilt_real hc.le,P.curve_tilt hc hk A hA]
    exact integral_congr_ae (ae_restrict_of_ae (ha.mono fun _ hw => hw.symm))
  refine ⟨g,hg.measurable,?_,?_,ht⟩
  · have hi := ht univ MeasurableSet.univ
    letI := P.tilt_probability hc.le k
    rw [setIntegral_univ,probReal_univ] at hi
    by_contra h
    exact one_ne_zero (hi.trans (integral_undef h))
  · filter_upwards [ha,P.lap_turns hc] with ω hw hh
    rw [hw]
    refine ⟨mul_pos (lap_range (modes_pos _) hs).1 (exp_pos _),?_⟩
    rw [hh _ hs C,show 2*(k^2/2) = k^2 by ring, sqrt_sq_eq_abs]

assert_kernel_only Process.tilt_density
end TetraStereo.Engine.RingSaddle.Wiener
