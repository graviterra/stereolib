import TetraStereo.Engine.RingRotorSplitCaptureFixed

/-! # Fixed-level joint marking for iid clocks and arbitrary launch sequences -/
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

local instance fixedLevelIidMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance fixedLevelIidBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩


open Vary.Anchor

variable {ι : Type} [Fintype ι] {t : ι → ℝ}

theorem Process.iid_fixed_errors
    (H : Process ν ℱ B) (ha : 0 < a)
    (A : WalkLaw μ X M) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L (variance (X 0) μ)) (hp : ∀ n, covers 1 (N n))
    (hb : 0 < b) (hd : b < d) (u : ℕ → ℝ) (ht : ∀ i, t i ∈ Ioo b d)
    (φ : ProbeTest ι) :
    Tendsto (fun n => ∫ ω, ∫ w, φ (measuredPacket ha (L n) b d (N n) (fun i => X i ω),
      fun i => fittedError ha (SplitExit.walk (fun j => X j ω)) (hp n) (u n) w (t i * L n))
        ∂source (N n) ∂μ) atTop
      (𝓝 (∫ ω, labelValue φ (marks (track B ω) b d) (labelNumber (track B ω) b t) ∂ν)) := by
  have h := H.fixed_errors ha A.positive hl hs hn hp
    (halfWalk_nodes X A.positive hs) (ae_of_all _ (halfPath_at H))
    (fun n => (halfWalk_meas A.meas _ (L n)).aemeasurable) (halfPath_meas H).aemeasurable
    (A.global_donsker H hl hs) (fun _ => A.meas) hb hd ht φ

  refine h.congr fun n => integral_congr_ae (ae_of_all _ fun ω => ?_)
  unfold levelValue
  apply integral_congr_ae
  filter_upwards [simultaneous ha (SplitExit.walk (fun j => X j ω)) (hp n)] with w hw
  simp only [hw (u n)]

assert_kernel_only Process.iid_fixed_errors
end TetraStereo.Engine.RingSaddle.Wiener
