import TetraStereo.Engine.RingRotorSplitBiasNewRWeak

/-! # Actual fitted-velocity shapes, indicators and offsets in a single probability law -/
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
local instance posMeasRFitted : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelRFitted : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

def fittedDisplay (ha : 0 < α) (X : ℕ → ℝ) {M : Option ℕ} (hm : covers 1 M)
    (u : ℝ) (a : Fin (k+1) → ℝ) (L : ℝ) (R : Fin k → ℝ) : ProbabilityMeasure (Display k) :=
  ⟨(source M).map (displayed a L R ∘ fittedError ha X hm u),
    Measure.isProbabilityMeasure_map ((displayed_meas ..).comp
      (fittedError_meas ha X hm u)).aemeasurable⟩

variable {R : ℕ → Fin (marks f b d).1 → ℝ} {A : ℕ → Fin ((marks f b d).1+1) → ℝ}

/-- The theorem applies to every launch sequence. Each row may
independently use a finite or infinite nonempty record. -/
theorem Centers.fitted_joint (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d) (H : Centers ha S N L f b d R)
    (hA : Tendsto A atTop (𝓝 (panelSites f b d))) (hi : ∀ᶠ n in atTop, ∀ i, A n i ∈ Icc b d)
    (u : ℕ → ℝ) :
    Tendsto (fun n => fittedDisplay ha (S n) (hn n) (u n) (A n) (L n) (R n))
      atTop (𝓝 (displayLaw _)) := by
  refine (H.joint ha hn h hf hN hd hs hA hi).congr fun n => ?_
  apply Subtype.ext
  apply Measure.map_congr
  filter_upwards [simultaneous ha (S n) (hn n)] with ω hω
  exact congrArg (displayed (A n) (L n) (R n)) (hω (u n)).symm

assert_kernel_only Centers.fitted_joint
end TetraStereo.Engine.RingSaddle.Vary.Anchor
