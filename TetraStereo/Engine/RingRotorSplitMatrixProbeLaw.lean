import TetraStereo.Engine.RingRotorSplitMatrixProbeCorr
import TetraStereo.Engine.RingRotorSplitArcThin

/-! # The conditional weak law of every fixed interior score panel -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral Response.Clock Profile.Block Wiener

variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ}
variable {ι : Type} [Fintype ι]

theorem fixed_probes (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
    (h : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) (hA : strictOn f b d)
    (t : ι → ℝ) (ht : ∀ i, t i ∈ Icc b d) (hz : ∀ i, t i ∉ turnSetList f b d) :
    Tendsto (fun n => (horizon ha (S n) (hn n)).panel (fun i => t i * L n)) atTop
      (𝓝 (labels (fun i => probeIndex (turnSetList f b d) (t i)))) := by
  refine convergence (fun n => (horizon ha (S n) (hn n)).gaussian (fun i => t i * L n))
    (labels_gaussian _) (fun n _ => (horizon ha (S n) (hn n)).corr_self _) ?_
  intro i j
  rw [delta]
  rcases lt_trichotomy (t i) (t j) with hlt|he|hgt
  · exact probe_ordered ha hn h hf hN hA (ht i) (ht j) (hz i) (hz j) hlt
  · simp [he,Horizon.corr_self]
  simp only [@eq_comm _ (probeIndex (turnSetList f b d) (t i))
    (probeIndex (turnSetList f b d) (t j))]
  exact (probe_ordered ha hn h hf hN hA (ht j) (ht i) (hz j) (hz i) hgt).congr
    (fun n => (horizon ha (S n) (hn n)).corr_symm _ _)

omit [Fintype ι] in
theorem probe_sample (A : Finset ℝ) (t : ι → ℝ) :
    (labels (fun i => probeIndex A (t i)) : Measure (ι → ℝ)) =
      Arc.noiseLaw.map (fun x i => x (probeIndex A (t i)).val) := by
  change (Launch.FiniteShift.standard (Fin (A.card+1))).map
    (fun (x : Fin (A.card+1) → ℝ) i => x (probeIndex A (t i))) = _
  rw [← Arc.sample_law,Measure.map_map (by fun_prop) (Arc.measurable_sample _)]
  rfl

assert_kernel_only fixed_probes
assert_kernel_only probe_sample
end TetraStereo.Engine.RingSaddle.Vary.Anchor
