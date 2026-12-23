import TetraStereo.Engine.RingRotorSplitDonskerBrownian
import TetraStereo.Engine.RingRotorSplitMatrixCentralCLT

/-! # Every fixed number of coarse blocks has the Brownian polygon limit -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

local instance dCoarseM : MeasurableSpace C(Interval,ℝ) := borel _
local instance dCoarseB : BorelSpace C(Interval,ℝ) := ⟨rfl⟩

variable {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {ℱ : Filtration ℝ mΩ'} {B : ℝ → Ω' → ℝ}

theorem WalkLaw.coarse_limit (H : WalkLaw μ X K) (P : Wiener.Process ν ℱ B)
    (m : ℕ) (hm : 0 < m) :
    Tendsto (β := ProbabilityMeasure C(Interval,ℝ))
      (fun n => ⟨μ.map (coarse X (variance (X 0) μ) m n), Measure.isProbabilityMeasure_map
        (coarse_meas H.meas _ m n).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (meshPath P m), Measure.isProbabilityMeasure_map
        (meshPath_meas P m).aemeasurable⟩) := by
  let v := variance (X 0) μ
  have hq := Nat.tendsto_div_const_atTop hm.ne'
  have hl : Tendsto (fun n => H.blockLaw m (n/m)) atTop
      (𝓝 (⟨ν.map (increments B m), Measure.isProbabilityMeasure_map
        (increments_meas P m).aemeasurable⟩ : ProbabilityMeasure (Fin m → ℝ))) := by
    have he : (⟨ν.map (increments B m), Measure.isProbabilityMeasure_map
        (increments_meas P m).aemeasurable⟩ : ProbabilityMeasure (Fin m → ℝ)) =
        ⟨Launch.FiniteShift.standard (Fin m),inferInstance⟩ := Subtype.ext (P.grid_law m hm)
    rw [he]
    exact (H.block_clt m).comp hq
  refine Response.mapping_laws
    (fun n => (H.blocks_meas v m (n/m)).aemeasurable)
    (increments_meas P m).aemeasurable hl
    (fun n => (coarse_meas H.meas v m n).aemeasurable) (meshPath_meas P m).aemeasurable ?_
  filter_upwards with ω
  intro u hu w hw
  rw [mesh_eq P hm ω]
  refine ((continuous_assemble m).continuousAt.tendsto.comp
    (((factor_limit hm H.positive).comp hu).prodMk_nhds hw)).congr' ?_
  filter_upwards [(hq.comp hu).eventually (eventually_gt_atTop 0)] with i hi
  exact (coarse_eq (X := X) hm hi H.positive (w i)).symm

assert_kernel_only WalkLaw.coarse_limit
end TetraStereo.Engine.RingSaddle.Width
