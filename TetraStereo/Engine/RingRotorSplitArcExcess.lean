import TetraStereo.Engine.RingRotorSplitArcRice

/-! # Exact accounting for velocity zeros missed by a mesh -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.Experiment
open Launch.FiniteShift Mesh
variable {ι : Type} [Fintype ι] (E : Experiment ι) {s t : ℝ}

def missed (s t : ℝ) (n : ℕ) :=
  {w | E.flips s t n w < E.zeroCount s t w}

lemma missed_cost (h : s < t) (n : ℕ) (w : ι ⊕ ι → ℝ) :
    E.flips s t n w + (E.missed s t n).indicator (fun _ => (1:ℝ≥0∞)) w ≤
      E.zeroCount s t w := by
  by_cases hm : w ∈ E.missed s t n
  · rw [Set.indicator_of_mem hm]
    unfold missed zeroCount roots at hm
    simp only [mem_setOf_eq,lt_iSup_iff] at hm
    obtain ⟨A,hA,ha⟩ := hm
    refine le_iSup_of_le A (le_iSup_of_le hA ?_)
    unfold flips at ha ⊢
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp ha)
  · rw [Set.indicator_of_notMem hm,add_zero]
    exact sampling_lower (E.Z_continuous w) h n

/-- The bound applies to any number of equally spaced samples.
There is no independence assumption on the adjacent signs. -/
theorem missed_bound (h : s < t) (n : ℕ) :
    ENNReal.ofReal (E.mesh_prob s t n) + standard (ι ⊕ ι) (E.missed s t n) ≤
      ENNReal.ofReal (∫ x in s..t, E.pace x) := by
  have hm : NullMeasurableSet (E.missed s t n) (standard (ι ⊕ ι)) :=
    nullMeasurableSet_lt (E.flips_meas s t n).aemeasurable (E.count_meas h)
  rw [← E.rice h,← E.flips_mean,← lintegral_indicator_one₀ hm,
    ← lintegral_add_left (E.flips_meas s t n)]
  exact lintegral_mono (E.missed_cost h n)

theorem missed_endpoints (h : s < t) :
    arccos (E.covariance s t) / π + (standard (ι ⊕ ι)).real (E.missed s t 0) ≤
      ∫ x in s..t, E.pace x := by
  have he : E.mesh_prob s t 0 = arccos (E.covariance s t) / π := by
    rw [← E.velocity_opposite]
    simp [mesh_prob,node,odds]
  have hn : 0 ≤ ∫ x in s..t, E.pace x :=
    intervalIntegral.integral_nonneg h.le (fun _ _ => div_nonneg (sqrt_nonneg _) pi_pos.le)
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top (E.missed_bound h 0)
  rw [he,ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal hn,ENNReal.toReal_ofReal
      (div_nonneg (arccos_nonneg _) pi_pos.le)] at hi
  exact hi

assert_kernel_only missed_bound
assert_kernel_only missed_endpoints
end TetraStereo.Engine.RingSaddle.Spectral.Experiment
