import TetraStereo.Engine.RingRotorSplitBiasNewRTag

/-! # Uniformly bounded families on all switch-count strata at once -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical Width
open Vary.Anchor
variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a b d M v : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℝ}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {r : ℕ → ℝ} {q C : ℝ}

local instance velocityFamilyRStrataMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance velocityFamilyRStrataBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

open Spectral
variable {Y : ℕ → Ω → ℕ → ℝ} {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

theorem Process.marked_tagged
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, covers 1 (N n))
    (hu : Interpolates Y U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => Y n ω i))
    (hb : 0 < b) (hd : b < d) (hr : Tendsto r atTop (𝓝 q))
    (φ : ∀ k, Tagged k) (hφ : ∀ k, ‖φ k‖ ≤ C) :
    Tendsto (fun n => ∫ ω, familyProbe ha (hp n) b d (L n) (fun i => sliceTest (φ i) (r n))
      (SplitExit.walk (Y n ω)) (measuredPacket ha (L n) b d (N n) (Y n ω)) ∂μ) atTop
      (𝓝 (∫ ω, familyLimit (fun i => sliceTest (φ i) q) (marks (track B ω) b d) ∂ν)) := by
  have hc (n) : Covers 1 (N n) := by
    cases he : N n with
    | none => trivial
    | some j => exact hp n j he
  let P n ω := measuredPacket ha (L n) b d (N n) (Y n ω)
  let Q ω := marks (track B ω) b d
  have hmP (n) : AEMeasurable (P n) μ :=
    measuredPacket_meas ha (n := N n) (hc n) (hX n) (hs n) hd.le
  have hmQ : AEMeasurable Q ν := H.marks_meas hd.le (H.strict_tables hb hd)
  have hx (n) : AEMeasurable (fun ω => familyProbe ha (hp n) b d (L n)
      (fun i => sliceTest (φ i) (r n)) (SplitExit.walk (Y n ω)) (P n ω)) μ :=
    Vary.Anchor.select_meas (i := fun ω => (P n ω).1)
      (F := fun k ω => probeValue ha (hp n) b d (L n) (sliceTest (φ k) (r n))
        (SplitExit.walk (Y n ω)) (P n ω))
      (hmP n).fst (fun k => probeValue_meas ha (hp n) b d (L n) (sliceTest (φ k) (r n)) (hX n) (hmP n))
  have hy : AEMeasurable (fun ω => familyLimit (fun i => sliceTest (φ i) q) (Q ω)) ν :=
    Vary.Anchor.select_meas (i := fun ω => (Q ω).1)
      (F := fun k ω => limitValue (sliceTest (φ k) q) (Q ω)) hmQ.fst
      (fun k => (limitValue_meas (sliceTest (φ k) q)).comp_aemeasurable hmQ)
  have hw := mapping_laws hm hm' hLaw hx hy
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hw (by
      filter_upwards [H.strict_tables hb hd,hz] with ω ht he
      intro g hg w hw'
      have hs' := on_nodes (f := track B ω) hu hv hl hs hg he hw'
      have hn' : Long (N ∘ g) (L ∘ g) v := fun T hT => hg.eventually (hn _ hT)
      exact tracked_tagged ha (N := N ∘ g) (fun i => hp (g i))
        hs' (H.continuous ω) hn' hd ht (hr.comp hg) φ)) (clipReal C)
  have hcp (n : ℕ) (ω : Ω) : |familyProbe ha (hp n) b d (L n) (fun i => sliceTest (φ i) (r n))
      (SplitExit.walk (Y n ω)) (P n ω)| ≤ C :=
    (probeValue_bound ha (hp n) b d (L n) (sliceTest (φ (P n ω).1) (r n)) _ _).trans
      ((slice_bound _ _).trans (hφ _))
  have hcq (ω : Ω') : |familyLimit (fun i => sliceTest (φ i) q) (Q ω)| ≤ C :=
    (limitValue_bound (sliceTest (φ (Q ω).1) q) _).trans ((slice_bound _ _).trans (hφ _))
  simp_rw [ProbabilityMeasure.coe_mk,clip_integral (hx _) (hcp _),clip_integral hy hcq] at h
  exact h

assert_kernel_only Process.marked_tagged
end TetraStereo.Engine.RingSaddle.Wiener
