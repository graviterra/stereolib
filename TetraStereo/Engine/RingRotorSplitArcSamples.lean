import TetraStereo.Engine.RingRotorSplitArcIntegral

/-! # Mean crossing counts on a mesh -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.Experiment
open Launch.FiniteShift Mesh
variable {ι : Type} [Fintype ι] (E : Experiment ι)

def flips (s t : ℝ) (n : ℕ) (w : ι ⊕ ι → ℝ) : ℝ≥0∞ :=
  ((edges (fun x => E.Z x w) s t n).card : ℝ≥0∞)

def event (s t : ℝ) (n i : ℕ) :=
  {w | E.Z (node s t n i) w * E.Z (node s t n (i+1)) w < 0}

lemma event_meas (s t : ℝ) (n i : ℕ) : MeasurableSet (E.event s t n i) :=
  measurableSet_lt ((E.measurable_Z _).mul (E.measurable_Z _)) measurable_const

lemma flips_sum (s t : ℝ) (n : ℕ) :
    E.flips s t n = fun w => ∑ i ∈ Finset.range (n+1),
      (E.event s t n i).indicator (fun _ => (1 : ℝ≥0∞)) w := by
  funext w
  simp only [Set.indicator, event, mem_setOf_eq, Finset.sum_boole, flips, edges]

lemma flips_meas (s t : ℝ) (n : ℕ) : Measurable (E.flips s t n) := by
  rw [E.flips_sum]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (E.event_meas _ _ _ _)

lemma flips_mean (s t : ℝ) (n : ℕ) :
    ∫⁻ w, E.flips s t n w ∂standard (ι ⊕ ι) = ENNReal.ofReal (E.mesh_prob s t n) := by
  rw [E.flips_sum, lintegral_finset_sum _ (fun i _ =>
    measurable_const.indicator (E.event_meas s t n i)),mesh_prob]
  unfold odds
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact lintegral_indicator_one (E.event_meas s t n i)

assert_kernel_only flips_mean
end TetraStereo.Engine.RingSaddle.Spectral.Experiment
