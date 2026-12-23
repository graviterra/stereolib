import TetraStereo.Engine.RingRotorSplitDonskerLaw
import TetraStereo.Engine.RingRotorSplitWidthDense

/-! # Precision and storage for an iid molecular clock, with the functional limit proved -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K : ℝ}

local instance dPhysicalM : MeasurableSpace C(Interval,ℝ) := borel _
local instance dPhysicalB : BorelSpace C(Interval,ℝ) := ⟨rfl⟩

variable {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {ℱ : Filtration ℝ mΩ'} {B : ℝ → Ω' → ℝ}
open Split Split.Storage
variable {ι : Type*} [Fintype ι] [Unique ι] {S : Ω → Schedule ι}
  {α s c C : ℝ} {L : ℝ≥0}

theorem WalkLaw.physical_iid (A : WalkLaw μ X K) (P : Wiener.Process ν ℱ B)
    (D : Device ι) (H : ∀ ω, CompactSteps (S ω)) (M : BorelClock S)
    (ha : 0 ≤ α) (hc : 0 < c) (hL : 0 < (L:ℝ))
    (hs : 0 ≤ s) (hδ : Power.Size (fun n => D.mesh (n-1)) s)
    (h : ∀ᵐ ω ∂μ,
      c ≤ (H ω).lo ∧ (H ω).hi ≤ C ∧ (∀ j, AntilipschitzWith L (frame (S ω) j)) ∧
      ∀ j, (S ω).a j / (S ω).b j = exp (X j ω)) :
    Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun n => ⟨μ.map (pair (variance (X 0) μ)
        (fun m ω => information α m (fun j => X j ω))
        (fun m ω => storage D (H ω) m) n),
        Measure.isProbabilityMeasure_map (pair_meas
          (information_meas (x := fun ω j => X j ω) A.meas α)
          (fun _ i => oscillation_meas D H M i) (variance (X 0) μ) n).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (extreme ∘ unitPath P), Measure.isProbabilityMeasure_map
        (extreme_meas.comp_aemeasurable (unitPath_meas P).aemeasurable)⟩) := by
  refine physical_joint (K := K) (C := C) (x := fun ω j => X j ω)
    D H ha A.positive hc hL hs hδ A.meas (oscillation_meas D H M)
    (fun n => fine_meas A.meas (variance (X 0) μ) (n+1))
    (unitPath_meas P).aemeasurable ((A.donsker P).comp (tendsto_add_atTop_nat 1)) ?_
  filter_upwards [h,ae_all_iff.mpr A.clock.bounded] with ω hω hb
  exact ⟨hω.1,hω.2.1,hω.2.2.1,hω.2.2.2,hb,fun n => fine_nodes X _ n ω⟩

assert_kernel_only WalkLaw.physical_iid
end TetraStereo.Engine.RingSaddle.Width
