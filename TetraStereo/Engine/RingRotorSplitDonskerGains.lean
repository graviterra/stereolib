import TetraStereo.Engine.RingRotorSplitDonskerGlobal
import TetraStereo.Engine.RingRotorSplitProfilesFactors

/-! # Simplicity of all roots and their fixed-factor gains for iid clocks -/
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

local instance dGNMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance dGNBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem Process.iid_simple
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ))
    (hb : 0 < b) (hd : b < d) :
    Tendsto (fun n => μ {ω | ¬sound (tail ha (SplitExit.walk (fun i => X i ω)) 0 (N n))
      (b*L n) (d*L n)}) atTop (𝓝 0) :=
  H.simple_roots ha A.positive hl hs hn
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) hb hd

assert_kernel_only Process.iid_simple

theorem Process.iid_gains
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ))
    (hb : 0 < b) (hd : b < d) (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => μ {ω |
      let K := tail ha (SplitExit.walk (fun i => X i ω)) 0 (N n)
      ¬(∀ x ∈ roots K (b*L n) (d*L n), GainAt K x T ε)}) atTop (𝓝 0) :=
  H.clock_gains ha A.positive hl hs hn
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) hb hd T he

assert_kernel_only Process.iid_gains

end TetraStereo.Engine.RingSaddle.Wiener
