import TetraStereo.Engine.RingRotorSplitDonskerWindow

/-! # Compact-open weak convergence from weak convergence on every initial interval -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

local instance dPortM0 : MeasurableSpace C(Interval,ℝ) := borel _
local instance dPortB0 : BorelSpace C(Interval,ℝ) := ⟨rfl⟩
local instance dPortM1 : MeasurableSpace C(ℝ,ℝ) := borel _
local instance dPortB1 : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {ℱ : Filtration ℝ mΩ'} {B : ℝ → Ω' → ℝ}
variable {Y : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

set_option maxHeartbeats 500000 in
theorem from_windows (hm : ∀ n, Measurable (Y n)) (hz : Measurable Z)
    (hf : ∀ n ω, FlatStart (Y n ω)) (hg : ∀ ω, FlatStart (Z ω))
    (h : ∀ T > 0, Tendsto (β := ProbabilityMeasure C(Interval,ℝ))
      (fun n => ⟨μ.map (window T ∘ Y n), Measure.isProbabilityMeasure_map
        ((continuous_window T).measurable.comp (hm n)).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (window T ∘ Z), Measure.isProbabilityMeasure_map
        ((continuous_window T).measurable.comp hz).aemeasurable⟩)) :
    Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (Y n), Measure.isProbabilityMeasure_map (hm n).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hz.aemeasurable⟩) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro A hA
  simp only [ProbabilityMeasure.coe_mk,Measure.map_apply hz hA.measurableSet,
    fun n => Measure.map_apply (μ := μ) (hm n) hA.measurableSet]
  let D (m : ℕ) := (window m ∘ Z) ⁻¹' shadow A m
  have hb : limsup (fun m => ν (D m)) atTop ≤ ν (Z ⁻¹' A) := by
    refine Response.event_bound_ennreal (A_n := D) (A := Z ⁻¹' A) (fun _ => hz.aemeasurable)
      hz.aemeasurable tendsto_const_nhds ?_
    filter_upwards with ω
    intro n hn w hw hh
    exact shadow_limit hA (tendsto_natCast_atTop_atTop.comp hn) hw (fun _ => hg _) hh
  refine le_trans ?_ hb
  refine le_limsup_of_le (by isBoundedDefault) fun b hb' => ?_
  obtain ⟨m,hm',hl⟩ := ((eventually_gt_atTop 0).and hb').exists
  refine le_trans ?_ hl
  refine Response.event_bound_ennreal (A_n := fun n => Y n ⁻¹' A) (A := D m)
    (fun n => ((continuous_window m).measurable.comp (hm n)).aemeasurable)
    ((continuous_window m).measurable.comp hz).aemeasurable
    (h m (by positivity)) ?_
  filter_upwards with ω
  intro n _ w hw hh
  exact (show IsClosed (shadow A m) from isClosed_closure).mem_of_tendsto hw
    (Eventually.of_forall fun i => subset_closure ⟨Y (n i) (w i),⟨hh i,hf _ _⟩,rfl⟩)

assert_kernel_only from_windows
end TetraStereo.Engine.RingSaddle.Width
