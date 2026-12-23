import TetraStereo.Engine.RingRotorSplitCaptureBorel

/-! # Conditional zero patterns of the fitted velocity for every tracking approximation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

local instance patternMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance patternBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem Partition.fitted (H : Partition f b d a) (h : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v) (hd : b < d) (hs : strictOn f b d)
    (A : Finset (Fin k)) (u : ℝ) :
    (∀ n, MeasurableSet {ω | realizes (fittedError ha (S n) (hn n) u ω) b d a (L n) A}) ∧
    Tendsto (fun n => (source (N n)).real {ω |
      realizes (fittedError ha (S n) (hn n) u ω) b d a (L n) A})
      atTop (𝓝 ((1/2:ℝ)^k)) := by
  refine ⟨fun n => (H.borel (h.scale n) A).preimage (fittedError_meas ha (S n) (hn n) u),
    (H.zero_pattern ha hn h hf hN hd hs A).congr fun n => ?_⟩
  apply measureReal_congr
  filter_upwards [simultaneous ha (S n) (hn n)] with ω hω
  exact congrArg (fun g : C(ℝ,ℝ) => realizes g b d a (L n) A) (hω u).symm

theorem strict_patterns (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (hd : b < d) (hs : strictOn f b d)
    (A : Finset (Fin (marks f b d).1)) (u : ℝ) :
    Tendsto (fun n => (source (N n)).real {ω |
      realizes (fittedError ha (S n) (hn n) u ω) b d (probes b d (numbered f b d)) (L n) A})
      atTop (𝓝 ((1/2:ℝ)^(marks f b d).1)) :=
  ((numbered_partition hd hs).fitted ha hn h hf hN hd hs A u).2

assert_kernel_only Partition.fitted
assert_kernel_only strict_patterns
end TetraStereo.Engine.RingSaddle.Vary.Anchor
