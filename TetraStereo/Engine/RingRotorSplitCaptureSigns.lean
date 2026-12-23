import TetraStereo.Engine.RingRotorSplitMatrixCurvePanel
import TetraStereo.Engine.RingRotorSplitCaptureWide
import TetraStereo.Engine.RingRotorSplitArcCoins
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Every prescribed pattern of changes has its own limiting probability -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.Arc
open Launch (normal)
open Launch.FiniteShift (standard)
variable {k : ℕ}

theorem stable_changes (r : Finset (Fin k)) :
    standard (Fin (k+1)) (frontier {w | flips w = r}) = 0 := by
  haveI : NoAtoms normal := noAtoms_gaussianReal one_ne_zero
  have hn (i : Fin (k+1)) : ∀ᵐ w ∂standard (Fin (k+1)), w i ≠ 0 := by
    have h := (measurePreserving_eval (fun _ : Fin (k+1) => normal) i).quasiMeasurePreserving
    exact h.ae (show ∀ᵐ x ∂normal, x ≠ 0 by rw [ae_iff]; simp)
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_all_iff.mpr hn] with w hw
  have hf : ∀ᶠ y in 𝓝 w, flips y = flips w := by
    have hb : ∀ᶠ y in 𝓝 w, ∀ i, bits y i = bits w i := by
      refine eventually_all.mpr fun i => ?_
      rcases lt_or_gt_of_ne (hw i) with h|h
      · filter_upwards [((continuous_apply i).tendsto w).eventually (gt_mem_nhds h)] with y hy
        simp only [bits,sign,decide_eq_true hy.le,decide_eq_true h.le]
      · filter_upwards [((continuous_apply i).tendsto w).eventually (lt_mem_nhds h)] with y hy
        simp only [bits,sign,decide_eq_false hy.not_ge,decide_eq_false h.not_ge]
    exact hb.mono fun _ hy => congrArg changes (funext hy)
  intro hu
  rcases (show w ∈ closure {y | flips y = r} ∧ w ∉ interior {y | flips y = r} from hu)
    with ⟨hcl,hint⟩
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hcl _ hf
  exact hint (mem_interior_iff_mem_nhds.mpr (hf.mono fun x hx => hx.trans (hy.symm.trans hy')))

theorem pattern_limit {P : ℕ → ProbabilityMeasure (Fin (k+1) → ℝ)}
    (h : Tendsto P atTop (𝓝 (⟨standard _,inferInstance⟩ : ProbabilityMeasure (Fin (k+1) → ℝ))))
    (r : Finset (Fin k)) :
    Tendsto (fun n => (P n : Measure (Fin (k+1) → ℝ)).real {w | flips w = r}) atTop (𝓝 ((1/2:ℝ)^k)) := by
  rw [← fair_changes r]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (stable_changes r))

assert_kernel_only pattern_limit
end TetraStereo.Engine.RingSaddle.Spectral.Arc
