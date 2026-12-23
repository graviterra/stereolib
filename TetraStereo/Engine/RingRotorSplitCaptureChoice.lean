import TetraStereo.Engine.RingRotorSplitCaptureJointTest

/-! # Joint tests chosen by the observed number of response roots -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance choiceTestSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance choiceTestBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Vary.Anchor

open Spectral

open Launch (Bath)
variable {ι : Type} [Fintype ι] {t : ι → ℝ}

variable {M : Option ℕ} {Y : Ω → ℕ → ℝ}

def completeTest (ha : 0 < a) (hp : covers 1 M) (b d x : ℝ) (t : ι → ℝ)
    (φ : ∀ k, JointTest ι k) (s : ℕ → ℝ) (p : Packet) :=
  jointValue ha hp b d x t (φ p.1) s p

def completeLimit (φ : ∀ k, JointTest ι k) (p : Packet) (j : ι → ℕ) :=
  jointLimit (φ p.1) p j

omit [IsProbabilityMeasure μ] in
theorem completeTest_meas (ha : 0 < a) (hp : covers 1 M) (b d x : ℝ) (t : ι → ℝ)
    (φ : ∀ k, JointTest ι k) (hx : ∀ i, Measurable fun ω => Y ω i)
    {p : Ω → Packet} (hm : AEMeasurable p μ) :
    AEMeasurable (fun ω => completeTest ha hp b d x t φ (SplitExit.walk (Y ω)) (p ω)) μ :=
  Vary.Anchor.select_meas hm.fst (fun k => jointValue_meas ha hp b d x t (φ k) hx hm)

omit [IsProbabilityMeasure μ] in
theorem completeLimit_meas (φ : ∀ k, JointTest ι k)
    {p : Ω → Packet} {j : Ω → ι → ℕ} (hm : AEMeasurable p μ) (hj : AEMeasurable j μ) :
    AEMeasurable (fun ω => completeLimit φ (p ω) (j ω)) μ :=
  Vary.Anchor.select_meas hm.fst (fun k => (jointLimit_meas (φ k)).comp_aemeasurable (hm.prodMk hj))

assert_kernel_only completeTest_meas
assert_kernel_only completeLimit_meas
end TetraStereo.Engine.RingSaddle.Wiener
