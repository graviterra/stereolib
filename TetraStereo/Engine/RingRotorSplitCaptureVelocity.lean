import TetraStereo.Engine.RingRotorSplitCaptureStratum

/-! # Integrating a bounded functional against the clock and the conditional bath -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance velocityTestSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance velocityTestBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Vary.Anchor

open Spectral
variable {k : ℕ}

def clipReal (C : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  ⟨⟨fun x => min |C| (max (-|C|) x),by fun_prop⟩,by
    have hh (x : ℝ) : -|C| ≤ min |C| (max (-|C|) x) :=
      le_min (by linarith [abs_nonneg C]) (le_max_left _ _)
    refine ⟨2*|C|,fun x y => ?_⟩
    rw [Real.dist_eq]
    change |min |C| (max (-|C|) x) - min |C| (max (-|C|) y)| ≤ _
    exact abs_le.mpr ⟨by linarith [hh x,min_le_left |C| (max (-|C|) y)],
      by linarith [hh y,min_le_left |C| (max (-|C|) x)]⟩⟩

omit [IsProbabilityMeasure μ] in
theorem clip_integral {Y : Ω → ℝ} {C : ℝ} (hy : AEMeasurable Y μ) (hb : ∀ ω, |Y ω| ≤ C) :
    (∫ x, clipReal C x ∂μ.map Y) = ∫ ω, Y ω ∂μ := by
  rw [integral_map hy (clipReal C).continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  have hw := abs_le.mp ((hb ω).trans (le_abs_self C))
  exact (congrArg (min |C|) (max_eq_right hw.1)).trans (min_eq_right hw.2)

theorem Process.marked_velocity
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : 0 < b) (hd : b < d) (φ : Vary.Anchor.Test k) :
    Tendsto (fun n => ∫ ω, probeValue ha (hp n) b d (L n) φ (SplitExit.walk (X n ω))
      (measuredPacket ha (L n) b d (N n) (X n ω)) ∂μ) atTop
      (𝓝 (∫ ω, limitValue φ (marks (track B ω) b d) ∂ν)) := by
  have hc (n) : Covers 1 (N n) := by
    cases he : N n with
    | none => trivial
    | some j => exact hp n j he
  have hx (n) := probeValue_meas ha (hp n) b d (L n) φ (hX n)
    (measuredPacket_meas (μ := μ) ha (n := N n) (hc n) (hX n) (hs n) hd.le)
  have hy := (limitValue_meas φ).comp_aemeasurable
    (H.marks_meas hd.le (H.strict_tables hb hd))
  have hw := mapping_laws hm hm' hLaw hx hy
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hw (by
      filter_upwards [H.strict_tables hb hd,hz] with ω ht he
      intro r hr w hw'
      have hs' := on_nodes (f := track B ω) hu hv hl hs hr he hw'
      have hn' : Long (N ∘ r) (L ∘ r) v := fun T hT => hr.eventually (hn _ hT)
      exact tracked_markings ha (N := N ∘ r) (fun i => hp (r i))
        hs' (H.continuous ω) hn' hd ht φ)) (clipReal ‖φ‖)
  simp_rw [ProbabilityMeasure.coe_mk,clip_integral (hx _)
    (fun _ => probeValue_bound ha _ _ _ _ φ _ _),
    clip_integral hy (fun _ => limitValue_bound φ _)] at h
  exact h

assert_kernel_only Process.marked_velocity
end TetraStereo.Engine.RingSaddle.Wiener
