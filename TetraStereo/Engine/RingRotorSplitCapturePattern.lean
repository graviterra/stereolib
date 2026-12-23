import TetraStereo.Engine.RingRotorSplitCaptureCells

/-! # All sign patterns on the original molecular stream -/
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

open Launch (Bath)
def signPanel (ha : 0 < α) (X : ℕ → ℝ) (M : Option ℕ) (a : Fin (k+1) → ℝ)
    (x : ℝ) (ω : Bath) (i : Fin (k+1)) := trajectory ha X M (a i*x) ω

theorem signPanel_flips (X : ℕ → ℝ) {M : Option ℕ} (hm : covers 1 M) (x : ℝ) :
    ∀ᵐ ω ∂source M, Arc.flips (signPanel ha X M a x ω) =
      (actual ha X hm).opposite (leftProbes a x) (rightProbes a x) ω := by
  have hz : ∀ᵐ ω ∂source M, ∀ i, signPanel ha X M a x ω i ≠ 0 :=
    ae_all_iff.mpr fun i => (actual ha X hm).zero (a i*x)
  filter_upwards [hz] with ω hw
  ext i
  let w := signPanel ha X M a x ω
  change i ∈ Arc.flips w ↔ i ∈ _
  rw [ScoreCurve.opposite, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  change _ ↔ w i.castSucc * w i.succ < 0
  have hx : w i.castSucc ≠ 0 := hw i.castSucc
  have hy : w i.succ ≠ 0 := hw i.succ
  simp only [Arc.flips, Arc.changes, Finset.mem_filter, Finset.mem_univ, true_and, Arc.bits, Arc.sign]
  rw [mul_neg_iff]
  rcases hx.lt_or_gt with hx|hx <;> rcases hy.lt_or_gt with hy|hy <;> simp [*] <;> grind

theorem Partition.fair (H : Partition f b d a) (h : Tracks f S L v)
    (hf : Continuous f) (hN : Long N L v) (A : Finset (Fin k)) :
    Tendsto (fun n => (source (N n)).real {ω | (actual ha (S n) (hn n)).opposite
      (leftProbes a (L n)) (rightProbes a (L n)) ω = A}) atTop (𝓝 ((1/2:ℝ)^k)) := by
  refine (Arc.pattern_limit (split_limit ha hn H.split H.mono h hf hN) A).congr fun n => ?_
  have hm : Measurable (signPanel ha (S n) (N n) a (L n)) :=
    measurable_pi_lambda _ fun i => (actual ha (S n) (hn n)).measurable_Z _
  rw [← actual_panel,measureReal_def,measureReal_def]
  change ((source (N n)).map (signPanel ha (S n) (N n) a (L n)) _).toReal = _
  rw [Measure.map_apply hm (Arc.flips_meas A)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [signPanel_flips (a := a) ha (S n) (hn n) (L n)] with ω he
  exact congrArg (fun D => D = A) he

assert_kernel_only Partition.fair
end TetraStereo.Engine.RingSaddle.Vary.Anchor
