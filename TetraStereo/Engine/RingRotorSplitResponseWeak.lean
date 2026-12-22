import TetraStereo.Engine.RingRotorSplitResponseSequence
import TetraStereo.Engine.RingRotorSplitResponseMapping
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Joint closed-set bound for heights, marginal responses and gains

The hypothesis is the functional central limit theorem on the clock.
No common coupling, bounded increments or separation hypothesis is used.
The two laws may be on different probability spaces.
-/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Extrema

variable {Ω Ω' ι : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)} {C K : ι → ℝ}
  [Countable ι]

local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

/-- Portmanteau form of the joint process limit. Even for tests without a
measurability proof, the inequality holds for outer probabilities. -/
theorem Process.response_closed [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H : Process ν ℱ B) (ha : 0 ≤ a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, Covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hc : ∀ i, 0 < C i) (hk : ∀ i, 0 < K i)
    (A : Set (Observation ι)) (hA : ClosedEvent C A) :
    limsup (fun n => μ.real {ω | observation C K a (L n) (N n) (X n ω) ∈ A}) atTop ≤
      ν.real {ω | limitObs C K (track B ω) ∈ A} := by
  apply event_bound hm hm' hLaw
  filter_upwards [H.response_sequence ha hv hl hs hn hp hu hz hc hk] with ω h
  intro r hr w ht
  exact hA _ _ (h r hr w ht)

assert_kernel_only Process.response_closed
end TetraStereo.Engine.RingSaddle.Wiener
