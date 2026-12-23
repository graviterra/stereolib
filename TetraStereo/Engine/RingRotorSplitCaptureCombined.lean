import TetraStereo.Engine.RingRotorSplitCaptureChoice
import TetraStereo.Engine.RingRotorSplitExistJointLimit

/-! # Averaging simultaneous local and fixed-level observation tests over all clocks -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance allObservationsSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance allObservationsBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Vary.Anchor

open Spectral

open Launch (Bath)
variable {ι : Type} [Fintype ι] {t : ι → ℝ}

theorem tracked_combined {S : ℕ → ℕ → ℝ} {f : ℝ → ℝ} (ha : 0 < a)
    (hn : ∀ n, covers 1 (N n)) (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (ht : ∀ i, t i ∈ Ioo b d)
    (hz : ∀ i, t i ∉ turnSetList f b d) (φ : ∀ k, JointTest ι k) :
    Tendsto (fun n => completeTest ha (hn n) b d (L n) t φ (S n)
      (packet (response ha S N n) (L n) b d)) atTop
      (𝓝 (completeLimit φ (marks f b d) (labelNumber f b t))) := by
  let P n := packet (response ha S N n) (L n) b d
  have hp : Tendsto P atTop (𝓝 (marks f b d)) := (hs.transfer ha h hf hN hd.le).2
  have he : ∀ᶠ n in atTop, (P n).1 = (marks f b d).1 :=
    hp.fst_nhds.eventually ((isOpen_discrete {(marks f b d).1}).mem_nhds (mem_singleton _))
  refine (tracked_joint ha hn h hf hN hd hs ht hz (φ (marks f b d).1)).congr' ?_
  filter_upwards [he] with n he'
  change jointValue ha (hn n) b d (L n) t (φ (marks f b d).1) (S n) (P n) =
    jointValue ha (hn n) b d (L n) t (φ (P n).1) (S n) (P n)
  rw [he']

theorem Process.all_observations
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : 0 < b) (hd : b < d) (ht : ∀ i, t i ∈ Ioo b d) (φ : ∀ k, JointTest ι k)
    {C : ℝ} (hC : ∀ k, ‖φ k‖ ≤ C) :
    Tendsto (fun n => ∫ ω, completeTest ha (hp n) b d (L n) t φ (SplitExit.walk (X n ω))
      (measuredPacket ha (L n) b d (N n) (X n ω)) ∂μ) atTop
      (𝓝 (∫ ω, completeLimit φ (marks (track B ω) b d) (labelNumber (track B ω) b t) ∂ν)) := by
  have hc (n) : Covers 1 (N n) := by
    cases he : N n with
    | none => trivial
    | some j => exact hp n j he
  have hx (n) := completeTest_meas ha (hp n) b d (L n) t φ (hX n)
    (measuredPacket_meas (μ := μ) ha (n := N n) (hc n) (hX n) (hs n) hd.le)
  have hy := completeLimit_meas φ (H.marks_meas hd.le (H.strict_tables hb hd))
    (H.labelNumber_meas hb (fun i => (ht i).1))
  have hw := mapping_laws hm hm' hLaw hx hy
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hw (by
      filter_upwards [H.strict_tables hb hd,hz,ae_all_iff.mpr (fun i => H.no_fixed_turn (t i))] with ω hA he hnt
      intro r hr w hw'
      have hs' := on_nodes (f := track B ω) hu hv hl hs hr he hw'
      have hn' : Long (N ∘ r) (L ∘ r) v := fun T hT => hr.eventually (hn _ hT)
      refine tracked_combined ha (N := N ∘ r) (fun i => hp (r i))
        hs' (H.continuous ω) hn' hd hA ht ?_ φ
      intro i hi
      apply hnt i
      unfold turnSetList at hi
      split at hi
      · simp only [Finite.mem_toFinset] at hi
        exact hi.2
      · simp at hi)) (clipReal C)
  simp_rw [ProbabilityMeasure.coe_mk,clip_integral (hx _)
    (fun _ => (jointValue_bound ha _ _ _ _ _ (φ _) _ _).trans (hC _)),
    clip_integral hy (fun _ => (jointLimit_bound (φ _) _ _).trans (hC _))] at h
  exact h

assert_kernel_only Process.all_observations
end TetraStereo.Engine.RingSaddle.Wiener
