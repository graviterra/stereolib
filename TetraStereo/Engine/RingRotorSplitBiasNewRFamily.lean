import TetraStereo.Engine.RingRotorSplitCaptureMolecule

/-! # Simultaneous tests at an observed packet size -/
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
  {k : ℕ} {a : Fin (k+1) → ℝ}

open TopologicalSpace
local instance posMeasRFamily : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelRFamily : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem select_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} {i : Ω → ℕ} (hi : AEMeasurable i μ) (h : ∀ n, AEMeasurable (F n) μ) :
    AEMeasurable (fun w => F (i w) w) μ := by
  let G := fun n => (h n).mk (F n)
  have hg : Measurable (fun p : ℕ × Ω => G p.1 p.2) :=
    measurable_from_prod_countable_right fun n => (h n).measurable_mk
  refine (hg.comp_aemeasurable (hi.prodMk aemeasurable_id)).congr ?_
  filter_upwards [ae_all_iff.mpr fun n => (h n).ae_eq_mk] with w hw
  exact (hw (i w)).symm

def familyProbe {M : Option ℕ} (ha : 0 < α) (hm : covers 1 M) (b d x : ℝ)
    (φ : ∀ k, Test k) (s : ℕ → ℝ) (p : Packet) := probeValue ha hm b d x (φ p.1) s p

def familyLimit (φ : ∀ k, Test k) (p : Packet) := limitValue (φ p.1) p

theorem tracked_family (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (φ : ∀ k, Test k) :
    Tendsto (fun n => familyProbe ha (hn n) b d (L n) φ (S n)
      (packet (response ha S N n) (L n) b d)) atTop (𝓝 (familyLimit φ (marks f b d))) := by
  let P n := packet (response ha S N n) (L n) b d
  have hp : Tendsto P atTop (𝓝 (marks f b d)) := (hs.transfer ha h hf hN hd.le).2
  have he : ∀ᶠ n in atTop, (P n).1 = (marks f b d).1 :=
    hp.fst_nhds.eventually ((isOpen_discrete {(marks f b d).1}).mem_nhds (mem_singleton _))
  refine (tracked_markings ha hn h hf hN hd hs (φ (marks f b d).1)).congr' ?_
  filter_upwards [he] with n he'
  change probeValue ha (hn n) b d (L n) (φ (marks f b d).1) (S n) (P n) =
    probeValue ha (hn n) b d (L n) (φ (P n).1) (S n) (P n)
  rw [he']

assert_kernel_only select_meas
assert_kernel_only tracked_family
end TetraStereo.Engine.RingSaddle.Vary.Anchor
