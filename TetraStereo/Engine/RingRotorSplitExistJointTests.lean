import TetraStereo.Engine.RingRotorSplitCaptureFixedIid
import TetraStereo.Engine.RingRotorSplitMatrixProbeBothLaw

/-! # Simultaneous testing of translated error paths and scores at fixed scales -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
open Launch (Bath)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {ι : Type} [Fintype ι] {t : ι → ℝ}

open TopologicalSpace
local instance posMeasJntTests : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelJntTests : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩


abbrev JointTest (ι : Type) (k : ℕ) :=
  BoundedContinuousFunction (Packet × Display k × (ι → ℝ)) ℝ

def jointValue {M : Option ℕ} (ha : 0 < α) (hp : covers 1 M) (b d x : ℝ)
    (t : ι → ℝ) (φ : JointTest ι k) (s : ℕ → ℝ) (p : Packet) :=
  if p.1 = k then
    ∫ w, φ (p, displayed (dividersOf k b d p) x (atScale k x p) (actualPath ha s hp w),
      fun i => actualPath ha s hp w (t i*x)) ∂source M
  else 0

def jointLimit (φ : JointTest ι k) (p : Packet) (j : ι → ℕ) :=
  if p.1 = k then
    ∫ w, φ (p, limiting (Arc.sample k w), fun i => w (j i)) ∂Arc.noiseLaw
  else 0

end TetraStereo.Engine.RingSaddle.Vary.Anchor
