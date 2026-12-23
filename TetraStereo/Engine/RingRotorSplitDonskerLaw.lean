import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TetraStereo.Engine.RingRotorSplitDonskerCoarse
import TetraStereo.Engine.RingRotorSplitBiasNewWTogether

/-! # Donsker's theorem for a bounded centered iid walk with positive variance -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

local instance dLawM : MeasurableSpace C(Interval,ℝ) := borel _
local instance dLawB : BorelSpace C(Interval,ℝ) := ⟨rfl⟩

variable {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {ℱ : Filtration ℝ mΩ'} {B : ℝ → Ω' → ℝ}

theorem WalkLaw.donsker (H : WalkLaw μ X K) (P : Wiener.Process ν ℱ B) :
    Tendsto (β := ProbabilityMeasure C(Interval,ℝ))
      (fun n => ⟨μ.map (fine X (variance (X 0) μ) n), Measure.isProbabilityMeasure_map
        (fine_meas H.meas _ n).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (unitPath P), Measure.isProbabilityMeasure_map
        (unitPath_meas P).aemeasurable⟩) :=
  together (fine_meas H.meas _) (coarse_meas H.meas _) (meshPath_meas P)
    (unitPath_meas P) (H.coarse_limit P) (fun ω => polygon_converges (unitPath P ω)) H.rare

omit [MeasurableSpace Ω] in
theorem fine_nodes (X : ℕ → Ω → ℝ) (v : ℝ) (n : ℕ) (ω : Ω) :
    Nodes (fun i => X i ω) n v (fine X v (n+1) ω) := by
  unfold fine ordinate
  simpa only [level,walkSum,walk,Nat.cast_add,Nat.cast_one] using
    polygon_nodes (fun i => X i ω) n v

assert_kernel_only WalkLaw.donsker
assert_kernel_only fine_nodes
end TetraStereo.Engine.RingSaddle.Width
