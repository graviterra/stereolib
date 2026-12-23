import TetraStereo.Engine.RingRotorSplitCaptureIid
import TetraStereo.Engine.RingRotorSplitMatrixPoissonMass

/-! # Actual iid crossing counts without conditioning on the number of response roots -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical Width Vary.Anchor Spectral

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a b d M : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance poissonIidMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance poissonIidBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem Process.iid_retained
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, covers 1 (N n))
    (hb : 0 < b) (hd : b < d) (j : ℕ) :
    Tendsto (fun n => ∫ ω,
      countMass ha (SplitExit.walk (fun i => X i ω)) (N n) (b*L n) (d*L n) j ∂μ) atTop
      (𝓝 (Switch.mass (log (d/b)/2) j)) := by
  have h := H.crossing_joint ha A.positive hl hs hn hp
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) (fun _ => A.meas) hb hd j 1
  simpa only [show ∀ q : Packet, (1 : BoundedContinuousFunction Packet ℝ) q = 1 from fun _ => rfl,one_mul,H.retained_mass hb hd] using h

assert_kernel_only Process.iid_retained
end TetraStereo.Engine.RingSaddle.Wiener
