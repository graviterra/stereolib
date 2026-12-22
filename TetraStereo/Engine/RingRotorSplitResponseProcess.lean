import TetraStereo.Engine.RingRotorSplitResponsePaths

/-!
# Molecular height, marginal response and fixed-factor gain, jointly in law

Inputs are the weak invariance principle for the interpolated clock
and a continuous Brownian process with the prescribed limiting law.
The process need not be defined on the space of molecular schedules.
The last factor permits countably many prescribed probes.
-/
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

local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {b d : ℝ}

/-- Joint convergence in C([b,d]) × L¹((b,d]) × (ℝ³)^ι.
A probe i returns height, marginal and gain from dividing amplitude by K i.
The Brownian mark is the one at first attainment. -/
theorem Process.response_law [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H : Process ν ℱ B) (ha : 0 ≤ a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, Covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : 0 < b) (hd : b ≤ d) (hc : ∀ i, 0 < C i) (hk : ∀ i, 0 < K i) :
    Tendsto (β := ProbabilityMeasure (Space b d ι))
      (fun n => ⟨μ.map (fun ω => bundle b d C (observation C K a (L n) (N n) (X n ω))),
        Measure.isProbabilityMeasure_map (bundle_meas ha (hp n) (hs n) hb hd C K (hX n))⟩)
      atTop (𝓝 ⟨ν.map (fun ω => bundle b d C (limitObs C K (track B ω))),
        Measure.isProbabilityMeasure_map (H.bundle_limit_meas hb hd C K)⟩) := by
  apply mapping_laws hm hm' hLaw (fun n => bundle_meas ha (hp n) (hs n) hb hd C K (hX n))
    (H.bundle_limit_meas hb hd C K)
  filter_upwards [H.path,H.response_sequence ha hv hl hs hn hp hu hz hc hk] with ω hf h
  intro r hr w ht
  refine bundle_tendsto (h r hr w ht) hb hd hc ?_ ?_
  · exact fun i => (observation_regular ha (hp _) (hs _) b d C K _).1
  · exact fun t ht' => (hf.high_cont (hb.trans_le ht'.1)).continuousWithinAt

assert_kernel_only Process.response_law
end TetraStereo.Engine.RingSaddle.Wiener
