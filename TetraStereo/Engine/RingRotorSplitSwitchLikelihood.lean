import TetraStereo.Engine.RingRotorSplitSwitchForecast

/-! # Finite-range likelihood from the centered conditional transform

This proof uses the tilted stopped experiment on a common sample space.
It does not postulate a switch intensity under the alternative.
-/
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

theorem Process.read_location (P : Process μ ℱ B) (hc : 0 < C) :
    ∃ V : Ω → ℝ, Measurable[switchData B C] V ∧ location B C =ᵐ[μ] V := by
  obtain ⟨G,_,hG,he⟩ := P.common_event
  let i : G → Ω := Subtype.val
  have ht : Measurable[curveData B C] (topAt B C) :=
    Extrema.observed_le.mp (show curveData B C ≤ curveData B C from le_rfl) C ⟨hc,le_rfl⟩
  have hm : StronglyMeasurable[MeasurableSpace.comap i (curveData B C)] (topAt B C ∘ i) :=
    ht.stronglyMeasurable.comp_measurable (comap_measurable i)
  rw [show MeasurableSpace.comap i (curveData B C) = _ from he C hc] at hm
  have aux : ∃ g : Ω → ℝ, StronglyMeasurable[switchData B C] g ∧ topAt B C ∘ i = g ∘ i := by
    letI : MeasurableSpace Ω := switchData B C
    exact hm.exists_eq_measurable_comp
  obtain ⟨g,hg,hfg⟩ := aux
  have hy : Measurable[switchData B C] (orientation B C) :=
    measurable_fst.comp (comap_measurable (fun ω => (orientation B C ω,ranges B C ω)))
  refine ⟨fun ω => g ω - C * ((1-orientation B C ω)/2),
    hg.measurable.sub (measurable_const.mul ((measurable_const.sub hy).div_const _)),?_⟩
  filter_upwards [P.path,hG] with ω hw hω
  have eq : topAt B C ω = g ω := congrFun hfg ⟨ω,hω⟩
  have heq : location B C ω = topAt B C ω - C*(1-Extrema.mark (track B ω) C) :=
    hw.endpoint hc
  rw [heq,eq,orientation]
  ring

theorem Process.curve_tilt (P : Process μ ℱ B) (hc : 0 < C) (hk : k ≠ 0) :
    ∀ A : Set Ω, MeasurableSet[curveData B C] A →
      (∫ ω in A, terminal B k C ω ∂μ) =
        ∫ ω in A, lap (rates C (ranges B C) ω) (k^2/2) * exp (k * location B C ω) ∂μ := by
  apply (P.curve_test_iff hc _ _).mpr
  intro A ha
  have hs : 0 < k^2/2 := by positivity
  obtain ⟨V,hV,he⟩ := P.read_location hc
  let X (ω : Ω) := exp (k*V ω)
  have hm : Measurable[switchData B C] X := (measurable_const.mul hV).exp
  have hA := (P.data_restart hc).sub A ha
  have hX : MemLp X 2 μ := by
    apply MemLp.of_bound (hm.mono (P.data_restart hc).sub le_rfl).aestronglyMeasurable
      (exp (|k| * C))
    filter_upwards [he] with ω hw
    unfold X
    rw [← hw,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (P.value_bound hc.le ω) (abs_nonneg _)
  have ht := (P.of_events hc (P.time_meas C).aemeasurable
    (P.path.mono fun _ hw => hw.hit_nonneg _) (P.completion_event hc)).law _ hs _
      (hm.stronglyMeasurable.indicator ha) (hX.indicator hA)
  rw [← integral_indicator hA,← integral_indicator hA]
  refine Eq.trans (integral_congr_ae ?_) (ht.trans (integral_congr_ae ?_))
  · filter_upwards [he] with ω hw
    by_cases haω : ω ∈ A
    · rw [indicator_of_mem haω,indicator_of_mem haω,show X ω = exp (k*V ω) from rfl,← hw,← exp_add,terminal,weight,location]
      congr 1
      ring
    · simp [haω]
  · filter_upwards [he] with ω hw
    by_cases haω : ω ∈ A <;> simp [haω,X,hw]

theorem Process.turn_likelihood (P : Process μ ℱ B) (hc : 0 < C) (hk : k ≠ 0)
    (ha : MeasurableSet[curveData B C] E) :
    (∫ ω in E, terminal B k C ω ∂μ) =
      ∫ ω in E, rangeFactor |k| C *
        (∏' r : Extrema.turns (track B ω) 0 C, rangeFactor |k| r) *
          exp (k * location B C ω) ∂μ := by
  rw [P.curve_tilt hc hk E ha]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [P.lap_turns hc] with ω hw
  rw [hw _ (by positivity) C,show 2*(k^2/2) = k^2 by ring, sqrt_sq_eq_abs]

assert_kernel_only Process.turn_likelihood
end TetraStereo.Engine.RingSaddle.Wiener
