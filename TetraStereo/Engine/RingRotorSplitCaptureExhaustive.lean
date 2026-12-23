import TetraStereo.Engine.RingRotorSplitCaptureHidden

/-! # Consistency of the zero list for a bounded iid clock and any launch sequence -/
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

local instance noExtraMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance noExtraBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩


open Vary.Anchor

def unlisted {T : Option ℕ} (ha : 0 < a) (hp : covers 1 T)
    (b d x u : ℝ) (s : ℕ → ℝ) (p : Packet) :=
  (source T).real {w | incomplete b d x p (fittedError ha s hp u w)}

theorem unlisted_eq {T : Option ℕ} (ha : 0 < a) (hp : covers 1 T)
    (b d x u : ℝ) (s : ℕ → ℝ) (p : Packet) :
    unlisted ha hp b d x u s p = missedMass ha hp b d x s p := by
  apply measureReal_congr
  filter_upwards [simultaneous ha s hp] with w hw
  exact congrArg (incomplete b d x p) (hw u)

theorem Process.iid_no_hidden
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, covers 1 (N n))
    (hb : 0 < b) (hd : b < d) (u : ℕ → ℝ) :
    Tendsto (fun n => ∫ ω, unlisted ha (hp n) b d (L n) (u n)
      (SplitExit.walk (fun i => X i ω)) (measuredPacket ha (L n) b d (N n) (fun i => X i ω)) ∂μ)
      atTop (𝓝 0) := by
  simp_rw [unlisted_eq]
  exact H.no_hidden ha A.positive hl hs hn hp
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) (fun _ => A.meas) hb hd

assert_kernel_only Process.iid_no_hidden

end TetraStereo.Engine.RingSaddle.Wiener
