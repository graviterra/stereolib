import TetraStereo.Engine.RingRotorSplitCaptureVelocity
import TetraStereo.Engine.RingRotorSplitBiasNewRFitted

/-! # Joint law for the actual fitted velocity, all response marks and retained offsets -/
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

local instance fittedSwitchMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance fittedSwitchBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩


open Vary.Anchor

def fitValue {k : ℕ} (ha : 0 < a) {T : Option ℕ} (hp : covers 1 T)
    (b d x u : ℝ) (φ : Vary.Anchor.Test k) (s : ℕ → ℝ) (p : Packet) :=
  if p.1 = k then
    ∫ w, φ (p,displayed (dividersOf k b d p) x (atScale k x p) (fittedError ha s hp u w)) ∂source T
  else 0

theorem fitValue_eq {k : ℕ} (ha : 0 < a) {T : Option ℕ} (hp : covers 1 T)
    (b d x u : ℝ) (φ : Vary.Anchor.Test k) (s : ℕ → ℝ) (p : Packet) :
    fitValue ha hp b d x u φ s p = probeValue ha hp b d x φ s p := by
  unfold fitValue probeValue
  split
  · apply integral_congr_ae
    filter_upwards [simultaneous ha s hp] with w hw
    rw [hw u]
  · rfl

/-- Unnormalised restriction to each count k, including k = 0.
The test is arbitrary bounded continuous on the product of the entire
packet and all translated paths, retention flags and offsets. -/
theorem Process.iid_marked_velocity {k : ℕ}
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, covers 1 (N n))
    (hb : 0 < b) (hd : b < d) (u : ℕ → ℝ) (φ : Vary.Anchor.Test k) :
    Tendsto (fun n => ∫ ω, fitValue ha (hp n) b d (L n) (u n) φ
      (SplitExit.walk (fun i => X i ω)) (measuredPacket ha (L n) b d (N n) (fun i => X i ω)) ∂μ)
      atTop (𝓝 (∫ ω, limitValue φ (marks (track B ω) b d) ∂ν)) := by
  simp_rw [fitValue_eq]
  exact H.marked_velocity ha A.positive hl hs hn hp
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) (fun _ => A.meas) hb hd φ

assert_kernel_only Process.iid_marked_velocity

end TetraStereo.Engine.RingSaddle.Wiener
