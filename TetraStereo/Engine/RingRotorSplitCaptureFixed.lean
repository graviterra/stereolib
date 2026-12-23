import TetraStereo.Engine.RingRotorSplitCaptureLevelClock

/-! # Averaging the joint error and mark test over all clocks -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance levelLawSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance levelLawBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Vary.Anchor

open Spectral

open Launch (Bath)
variable {ι : Type} [Fintype ι] {t : ι → ℝ}

theorem Process.fixed_errors
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : 0 < b) (hd : b < d) (ht : ∀ i, t i ∈ Ioo b d) (φ : ProbeTest ι) :
    Tendsto (fun n => ∫ ω, levelValue ha (hp n) t (L n) φ (SplitExit.walk (X n ω))
      (measuredPacket ha (L n) b d (N n) (X n ω)) ∂μ) atTop
      (𝓝 (∫ ω, labelValue φ (marks (track B ω) b d) (labelNumber (track B ω) b t) ∂ν)) := by
  have hc (n) : Covers 1 (N n) := by
    cases he : N n with
    | none => trivial
    | some j => exact hp n j he
  have hx (n) := levelValue_meas ha (hp n) t (L n) φ (hX n)
    (measuredPacket_meas (μ := μ) ha (n := N n) (hc n) (hX n) (hs n) hd.le)
  have hy := (labelValue_meas φ).comp_aemeasurable
    ((H.marks_meas hd.le (H.strict_tables hb hd)).prodMk
      (H.labelNumber_meas hb (fun i => (ht i).1)))
  have hw := mapping_laws hm hm' hLaw hx hy
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hw (by
      filter_upwards [H.strict_tables hb hd,hz,ae_all_iff.mpr (fun i => H.no_fixed_turn (t i))] with ω hA he hnt
      intro r hr w hw'
      have hs' := on_nodes (f := track B ω) hu hv hl hs hr he hw'
      have hn' : Long (N ∘ r) (L ∘ r) v := fun T hT => hr.eventually (hn _ hT)
      refine tracked_levels ha (N := N ∘ r) (fun i => hp (r i))
        hs' (H.continuous ω) hn' hd hA ht ?_ φ
      intro i hi
      apply hnt i
      unfold turnSetList at hi
      split at hi
      · simp only [Finite.mem_toFinset] at hi
        exact hi.2
      · simp at hi)) (clipReal ‖φ‖)
  simp_rw [ProbabilityMeasure.coe_mk,clip_integral (hx _)
    (fun _ => levelValue_bound ha _ _ _ φ _ _),
    clip_integral hy (fun _ => labelValue_bound φ _ _)] at h
  exact h

assert_kernel_only Process.fixed_errors
end TetraStereo.Engine.RingSaddle.Wiener
