import TetraStereo.Engine.RingRotorSplitDonskerGlobal
import TetraStereo.Engine.RingRotorSplitRetroFiltration
import TetraStereo.Engine.RingRotorSplitRetroSaturation

/-! # The stopping and fixed-time laws for centered iid ratios -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open Wiener Width

variable {Ω Ω' ι : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ℱ : Filtration ℝ m'} {B : ℝ → Ω' → ℝ} {X : ℕ → Ω → ℝ} {K a u k : ℝ}
    [Fintype ι] {b : ι → ℝ} {L : ℕ → ℝ}

local instance dStopMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance dStopBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem observed_walk (A : WalkLaw μ X K) :
    Online μ (pastRatios A.meas) X K (variance (X 0) μ) :=
  iid_natural A.meas A.independent A.same A.support A.center A.positive

theorem iid_stopping (A : WalkLaw μ X K) (P : Process ν ℱ B)
    (ha : 0 ≤ a) (ha' : a < 1) (hb : ∀ j, 0 < b j) (hb' : ∀ j, b j < 1)
    (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n) :
    Tendsto (β := ProbabilityMeasure (ι → ℝ × ℝ))
      (fun n => ⟨μ.map (timeArray X a (variance (X 0) μ) b (L n)), Measure.isProbabilityMeasure_map
        ((observed_walk A).array_meas ha ha' hb' (L n)).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (brownianArray B), Measure.isProbabilityMeasure_map (brownian_meas P)⟩) :=
  (observed_walk A).stopping_law P ha ha' hb hb' hl hs
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at P))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas P).aemeasurable
    (A.global_donsker P hl hs)

theorem iid_saturation (A : WalkLaw μ X K) (P : Process ν ℱ B)
    (ha : 0 ≤ a) (ha' : a < 1) (hu : 0 < u)
    (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n) (hk : 0 < k) :
    Tendsto (β := ProbabilityMeasure (ℝ × ℝ × ℝ))
      (fun n => ⟨μ.map (triple X a (L n) (variance (X 0) μ) u k), Measure.isProbabilityMeasure_map
        ((observed_walk A).triple_meas a (L n) u k).aemeasurable⟩) atTop
      (𝓝 ⟨ν.map (fun ω => tripleLimit (track B ω) u k),
        Measure.isProbabilityMeasure_map (limit_meas P u k)⟩) :=
  (observed_walk A).saturation_law P ha ha' hu hl hs
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at P))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas P).aemeasurable
    (A.global_donsker P hl hs) hk

assert_kernel_only iid_stopping
assert_kernel_only iid_saturation
end TetraStereo.Engine.RingSaddle.Depth
