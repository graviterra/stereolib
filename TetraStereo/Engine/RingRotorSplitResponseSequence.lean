import TetraStereo.Engine.RingRotorSplitResponseTopology

/-! # Continuity along arbitrary deterministic arrays of clock paths -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Extrema

variable {Ω Ω' ι : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)} {C K : ι → ℝ}
  [Countable ι]

theorem Process.response_sequence (H : Process ν ℱ B) (ha : 0 ≤ a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, Covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hc : ∀ i, 0 < C i) (hk : ∀ i, 0 < K i) :
    ∀ᵐ ω ∂ν, ∀ r : ℕ → ℕ, Tendsto r atTop atTop → ∀ w : ℕ → Ω,
      Tendsto (fun i => U (r i) (w i)) atTop (𝓝 (Z ω)) →
      Converges C (fun i => observation C K a (L (r i)) (N (r i)) (X (r i) (w i)))
        (limitObs C K (track B ω)) := by
  filter_upwards [H.path,hz,ae_all_iff.mpr (fun i => H.no_delay (hc i))] with ω hf he hd
  intro r hr w ht
  have h := on_nodes (f := track B ω) hu hv hl hs hr he ht
  have hn' : Long (N ∘ r) (L ∘ r) v := fun T hT => hr.eventually (hn _ hT)
  exact Response.Tracks.joint h hf ha hn' (fun i => hp (r i)) hc hk hd

assert_kernel_only Process.response_sequence
end TetraStereo.Engine.RingSaddle.Wiener
