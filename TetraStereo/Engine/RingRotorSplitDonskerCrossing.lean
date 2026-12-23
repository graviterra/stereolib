import TetraStereo.Engine.RingRotorSplitDonskerIid
import TetraStereo.Engine.RingRotorSplitLadderCombined

/-! # Conditional crossing mean and marked roots under the iid clock law -/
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

local instance dCrossMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance dCrossBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem Process.iid_crossings
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, covers 1 (N n))
    (hb : 0 < b) (hd : b < d) (u : ℝ) :
    ∃ Q : ProbabilityMeasure (Packet × ℝ≥0∞),
      (Q : Measure _) = ν.map (fun ω =>
        (marks (track B ω) b d,halfCount (marks (track B ω) b d))) ∧
      ∃ R : ℕ → ProbabilityMeasure (Packet × ℝ≥0∞),
      (∀ n, (R n : Measure _) = μ.map (fun ω =>
        (measuredPacket ha (L n) b d (N n) (fun i => X i ω),
         expectedTotal ha (N n) (SplitExit.walk (fun i => X i ω)) (b*L n) (d*L n) u))) ∧
      Tendsto R atTop (𝓝 Q) :=
  H.crossings_law ha A.positive hl hs hn hp
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) (fun _ => A.meas) hb hd u

assert_kernel_only Process.iid_crossings

end TetraStereo.Engine.RingSaddle.Wiener
