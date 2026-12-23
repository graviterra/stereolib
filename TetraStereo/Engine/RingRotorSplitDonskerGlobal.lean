import TetraStereo.Engine.RingRotorSplitDonskerZoom

/-! # The functional limit for the positive-time clock, on arbitrary scales -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

local instance dGlobalM0 : MeasurableSpace C(Interval,ℝ) := borel _
local instance dGlobalB0 : BorelSpace C(Interval,ℝ) := ⟨rfl⟩
local instance dGlobalM1 : MeasurableSpace C(ℝ,ℝ) := borel _
local instance dGlobalB1 : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {ℱ : Filtration ℝ mΩ'} {B : ℝ → Ω' → ℝ}
variable {T : ℝ} {a : ℕ → ℝ}

theorem WalkLaw.window_law (H : WalkLaw μ X K) (P : Wiener.Process ν ℱ B)
    (ha : Tendsto a atTop atTop) (hs : ∀ n, 0 < a n) (hT : 0 < T) :
    Tendsto (β := ProbabilityMeasure C(Interval,ℝ))
      (fun n => ⟨μ.map (window T ∘ halfWalk X (variance (X 0) μ) (a n)),
        Measure.isProbabilityMeasure_map
          ((continuous_window T).measurable.comp (halfWalk_meas H.meas _ _)).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (window T ∘ halfPath P), Measure.isProbabilityMeasure_map
        ((continuous_window T).measurable.comp (halfPath_meas P)).aemeasurable⟩) := by
  obtain ⟨ℱ',Q⟩ := P.dilate hT
  let v := variance (X 0) μ
  refine Response.mapping_laws
    (fun n => (fine_meas H.meas v (steps v T (a n))).aemeasurable)
    (unitPath_meas Q).aemeasurable ((H.donsker Q).comp (steps_top hT H.positive ha))
    (fun n => ((continuous_window T).measurable.comp (halfWalk_meas H.meas v (a n))).aemeasurable)
    ((continuous_window T).measurable.comp (halfPath_meas P)).aemeasurable ?_
  filter_upwards with ω
  intro u hu w hw
  rw [Function.comp_apply,window_limit P hT Q ω]
  refine (continuous_resize.continuousAt.tendsto.comp
    (((size_limit hT H.positive ha).comp hu).prodMk_nhds
      (((fraction_limit hT H.positive ha).comp hu).prodMk_nhds hw))).congr ?_
  exact fun i => (window_eq X hT H.positive (hs (u i)) (w i)).symm

theorem WalkLaw.global_donsker (H : WalkLaw μ X K) (P : Wiener.Process ν ℱ B)
    (ha : Tendsto a atTop atTop) (hs : ∀ n, 0 < a n) :
    Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (halfWalk X (variance (X 0) μ) (a n)),
        Measure.isProbabilityMeasure_map (halfWalk_meas H.meas _ _).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (halfPath P), Measure.isProbabilityMeasure_map
        (halfPath_meas P).aemeasurable⟩) :=
  from_windows (fun _ => halfWalk_meas H.meas _ _) (halfPath_meas P)
    (fun _ => halfWalk_flat X _ _) (halfPath_flat P)
    (fun _ => H.window_law P ha hs)

assert_kernel_only WalkLaw.window_law
assert_kernel_only WalkLaw.global_donsker
end TetraStereo.Engine.RingSaddle.Width
