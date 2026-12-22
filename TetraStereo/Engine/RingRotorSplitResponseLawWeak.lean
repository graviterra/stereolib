import TetraStereo.Engine.RingRotorSplitResponseLawEvents
import TetraStereo.Engine.RingRotorSplitResponseWeak

/-!
# Finite-dimensional convergence in distribution from a weak invariance principle

The clock and Brownian motion need only share a probability space.
No joint convergence or almost sure coupling is assumed.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TetraStereo.Engine.RingSaddle.Wiener
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ m}
  {B : ℝ → Ω → ℝ} {c d : ℝ} [IsProbabilityMeasure μ]
open Response Response.Clock
variable {ι : Type*} [Fintype ι] {X : ℕ → Ω → ℕ → ℝ} {L : ℕ → ℝ}
  {N : ℕ → Option ℕ} {a v : ℝ} {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω → C(ℝ,ℝ)}

local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem Process.vector_weak (H : Process μ ℱ B) (ha : 0 ≤ a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, Covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂μ, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n i, Measurable (fun ω => X n ω i))
    (hLaw : TendstoInDistribution U atTop Z μ)
    (C K : ι → ℝ) (hc : ∀ i, 0 < C i) (hk : ∀ i, 0 < K i) :
    TendstoInDistribution (fun n ω => responseVector C K a (L n) (N n) (X n ω))
      atTop (fun ω => limitVector C K (track B ω)) μ :=
  H.vector_of_closed ha hp hm C K hc
    (H.response_closed ha hv hl hs hn hp hu hz hLaw.forall_aemeasurable
      hLaw.aemeasurable_limit hLaw.tendsto hc hk)

assert_kernel_only Process.vector_weak
end TetraStereo.Engine.RingSaddle.Wiener
