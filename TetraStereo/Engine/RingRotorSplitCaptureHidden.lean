import TetraStereo.Engine.RingRotorSplitCaptureMissing

/-! # No hidden velocity zeros after averaging over clocks -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance missedTestSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance missedTestBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Vary.Anchor

open Spectral
theorem Process.no_hidden
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : 0 < b) (hd : b < d) :
    Tendsto (fun n => ∫ ω, missedMass ha (hp n) b d (L n) (SplitExit.walk (X n ω))
      (measuredPacket ha (L n) b d (N n) (X n ω)) ∂μ) atTop (𝓝 0) := by
  have hc (n) : Covers 1 (N n) := by
    cases he : N n with
    | none => trivial
    | some j => exact hp n j he
  have hx (n) := missedMass_meas ha (hp n) b d (L n) (hX n)
    (measuredPacket_meas (μ := μ) ha (n := N n) (hc n) (hX n) (hs n) hd.le)
  have hy : AEMeasurable (fun _ : Ω' => (0:ℝ)) ν := aemeasurable_const
  have hw := mapping_laws hm hm' hLaw hx hy
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hw (by
      filter_upwards [H.strict_tables hb hd,hz] with ω ht he
      intro r hr w hw'
      have hs' := on_nodes (f := track B ω) hu hv hl hs hr he hw'
      have hn' : Long (N ∘ r) (L ∘ r) v := fun T hT => hr.eventually (hn _ hT)
      exact tracked_cover ha (N := N ∘ r) (fun i => hp (r i))
        hs' (H.continuous ω) hn' hd ht)) (clipReal 1)
  have hc' (n) (ω : Ω) :
      |missedMass ha (hp n) b d (L n) (SplitExit.walk (X n ω))
        (measuredPacket ha (L n) b d (N n) (X n ω))| ≤ 1 := by
    unfold missedMass
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  simp_rw [ProbabilityMeasure.coe_mk,clip_integral (hx _) (hc' _),
    clip_integral hy (C := 1) (fun _ => by simp),integral_zero] at h
  exact h

assert_kernel_only Process.no_hidden
end TetraStereo.Engine.RingSaddle.Wiener
