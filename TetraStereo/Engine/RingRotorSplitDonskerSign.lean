import TetraStereo.Engine.RingRotorSplitDonskerTrend
import TetraStereo.Engine.RingRotorSplitBiasNewTransfer

/-! # The gain sign decision for a local mean shift on bounded iid clocks -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Classical Width

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a b d M : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance dShiftMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance dShiftBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem Process.iid_sign (H : Process ν ℱ B) (A : WalkLaw μ X M)
    {k c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hk : k ≠ 0)
    (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) :
    let E := fun n => {ω | 2 < factorGain (shifted X (variance (X 0) μ) k L) L N a 2 c n ω}
    Tendsto (fun n => μ.real (if 0 < k then (E n)ᶜ else E n))
      atTop (𝓝 (SplitTime.signError (2 * |k| * c))) := by
  have hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, (addTrend k ∘ halfPath H) ω t = drift B k t ω := by
    filter_upwards with ω
    intro t ht
    change k * max t 0 + halfPath H ω t = k * t + B t ω
    rw [max_eq_left ht,halfPath_at H ω t ht]
  exact H.drift_sign_transfer ha hc hk A.positive hl hs hn (shifted_nodes X A.positive hs k)
    hz (fun n => ((addTrend_cont k).measurable.comp
      (halfWalk_meas A.meas (variance (X 0) μ) (L n))).aemeasurable)
    ((addTrend_cont k).measurable.comp (halfPath_meas H)).aemeasurable
    (A.trend_limit H hl hs k) (fun n i => (A.meas i).add_const _)

assert_kernel_only Process.iid_sign
end TetraStereo.Engine.RingSaddle.Wiener
