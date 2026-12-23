import TetraStereo.Engine.RingRotorSplitCaptureCount
import TetraStereo.Engine.RingRotorSplitMatrixBinCount
import TetraStereo.Engine.RingRotorSplitLadderCombined

/-! # Joint convergence of the marked clock and conditional crossing probabilities -/
set_option autoImplicit false
noncomputable section
open Real Filter MeasureTheory Set Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open Response Response.Clock Profile.Block Classical

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω'] {ℱ : Filtration ℝ m} {ν : Measure Ω'}
  [IsProbabilityMeasure ν] {B : ℝ → Ω' → ℝ} {a v b d : ℝ}
  {L : ℕ → ℝ} {N : ℕ → Option ℕ} {X : ℕ → Ω → ℕ → ℝ}
  {U : ℕ → Ω → C(ℝ,ℝ)} {Z : Ω' → C(ℝ,ℝ)}

local instance crossSpace : MeasurableSpace C(ℝ,ℝ) := borel _
local instance crossBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Vary.Anchor
def binProb (j : ℕ) (p : Packet) : ℝ := p.1.choose j * (1/2:ℝ)^p.1

theorem binProb_meas (j : ℕ) : Measurable (binProb j) :=
  (measurable_of_countable (f := fun i : ℕ => (i.choose j:ℝ)*(1/2:ℝ)^i)).comp measurable_fst

theorem Process.crossing_mass_law
    (H : Process ν ℱ B) (ha : 0 < a)
    (hv : 0 < v) (hl : Tendsto L atTop atTop) (hs : ∀ n, 0 < L n)
    (hn : Long N L v) (hp : ∀ n, covers 1 (N n))
    (hu : Interpolates X U L v) (hz : ∀ᵐ ω ∂ν, ∀ t ≥ 0, Z ω t = B t ω)
    (hm : ∀ n, AEMeasurable (U n) μ) (hm' : AEMeasurable Z ν)
    (hLaw : Tendsto (β := ProbabilityMeasure C(ℝ,ℝ))
      (fun n => ⟨μ.map (U n), Measure.isProbabilityMeasure_map (hm n)⟩) atTop
      (𝓝 ⟨ν.map Z, Measure.isProbabilityMeasure_map hm'⟩))
    (hX : ∀ n i, Measurable (fun ω => X n ω i))
    (hb : 0 < b) (hd : b < d) (j : ℕ) :
    ∃ Q : ProbabilityMeasure (Packet × ℝ),
      (Q : Measure _) = ν.map (fun ω =>
        (marks (track B ω) b d,binProb j (marks (track B ω) b d))) ∧
      ∃ R : ℕ → ProbabilityMeasure (Packet × ℝ),
      (∀ n, (R n : Measure _) = μ.map (fun ω =>
        (measuredPacket ha (L n) b d (N n) (X n ω),
         countMass ha (SplitExit.walk (X n ω)) (N n) (b*L n) (d*L n) j))) ∧
      Tendsto R atTop (𝓝 Q) := by
  have hc (n) : Covers 1 (N n) := by
    cases he : N n with
    | none => trivial
    | some j => exact hp n j he
  have hx (n) := (measuredPacket_meas (μ := μ) ha (n := N n) (hc n)
    (hX n) (hs n) hd.le).prodMk (Vary.Anchor.mass_meas ha (hp n) (hX n)
      (b*L n) (d*L n) j).aemeasurable
  have hy := H.marks_meas hd.le (H.strict_tables hb hd)
  have hy' := hy.prodMk ((binProb_meas j).comp_aemeasurable hy)
  refine ⟨⟨_,Measure.isProbabilityMeasure_map hy'⟩,rfl,
    fun n => ⟨_,Measure.isProbabilityMeasure_map (hx n)⟩,fun _ => rfl,?_⟩
  apply mapping_laws hm hm' hLaw hx hy'
  filter_upwards [H.strict_tables hb hd,hz] with ω ht he
  intro r hr w hw'
  have h := on_nodes (f := track B ω) hu hv hl hs hr he hw'
  have hn' : Long (N ∘ r) (L ∘ r) v := fun T hT => hr.eventually (hn _ hT)
  exact (strictOn.transfer ht ha h (H.continuous ω) hn' hd.le).2.prodMk_nhds
    (conditional_binomial ha (N := N ∘ r) (fun i => hp (r i)) h (H.continuous ω) hn' hd ht j)

assert_kernel_only Process.crossing_mass_law
end TetraStereo.Engine.RingSaddle.Wiener
