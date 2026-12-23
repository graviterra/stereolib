import TetraStereo.Engine.RingRotorSplitDonskerIid
import TetraStereo.Engine.RingRotorSplitCapturePoisson

/-! # Observable splitting of crossings and response roots under the iid clock law -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical Width

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a b d M : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance crossSplitMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance crossSplitBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem Process.iid_split_observed
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, covers 1 (N n))
    (hb : 0 < b) (hd : b < d) (j k : ℕ) :
    Tendsto (fun n => ∫ ω, if (measuredPacket ha (L n) b d (N n) (fun i => X i ω)).1 = k+j then
      Vary.Anchor.countMass ha (SplitExit.walk (fun i => X i ω)) (N n) (b*L n) (d*L n) j else 0 ∂μ) atTop
      (𝓝 (Switch.mass (log (d/b)/2) j * Switch.mass (log (d/b)/2) k)) :=
  H.split_observed ha A.positive hl hs hn hp
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) (fun _ => A.meas) hb hd j k

assert_kernel_only Process.iid_split_observed

end TetraStereo.Engine.RingSaddle.Wiener
