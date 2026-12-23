import TetraStereo.Engine.RingRotorSplitBiasNewRBad
import TetraStereo.Engine.RingRotorSplitBiasNewRTrajectory

/-! # All score zeros lie at the predicted offsets in outer probability -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Spectral Spectral.Experiment Response.Clock
variable {L C : ℕ → ℝ} {l r z d : ℝ}

open Launch (normal)

private theorem anchors : ∀ u : ℝ≥0∞, 0 < u → ∃ m : ℝ, 0 < m ∧
    normal {x | |x| < m} + normal {x | |x| < m} < u := by
  let S (n : ℕ) := {x : ℝ | |x| < 1/((n:ℝ)+1)}
  have hm (n) : MeasurableSet (S n) :=
    measurableSet_lt measurable_id'.abs measurable_const
  have ha : Antitone S := by
    intro n k h x hx
    exact lt_of_lt_of_le hx (one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1)
      (by exact_mod_cast Nat.succ_le_succ h))
  have hi : (⋂ n, S n) ⊆ {0} := by
    intro x hx
    have hh : |x| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n => (show |x| < 1/((n:ℝ)+1) from mem_iInter.mp hx n).le)
    simpa using hh
  have ht := tendsto_measure_iInter_atTop (μ := normal)
    (fun n => (hm n).nullMeasurableSet) ha ⟨0,measure_ne_top normal _⟩
  haveI : NoAtoms normal := noAtoms_gaussianReal one_ne_zero
  rw [measure_mono_null hi (measure_singleton 0)] at ht
  have hh := ht.add ht
  rw [zero_add] at hh
  intro u hu
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds hu)).exists
  exact ⟨1/((n:ℝ)+1),by positivity,hn⟩

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : (n:ℕ) → Measure (Ω n)}
    (E : (n:ℕ) → ScoreCurve (μ n)) {A B : ℕ → ℝ} {ε : ℝ}

/-- No assumption of uniqueness of score zeros is required for this
estimate. The probability is outer and controls every zero simultaneously. -/
theorem offset_limit (he : 0 < ε) (hab : ∀ᶠ n in atTop, A n < B n)
    (h : Tendsto (fun n => ∫⁻ ω, Uniform.worst ((E n).error (A n) (B n) (C n))
      (A n) (B n) ω ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => μ n ((E n).bad (A n) (B n) (C n) ε)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ hx => (not_lt_of_ge (zero_le _) hx).elim,?_⟩
  intro u hu
  obtain ⟨m,hm,hmu⟩ := anchors u hu
  have hd := ENNReal.ofReal_pos.mpr (pow_pos (ScoreCurve.depth_pos he hm) 2)
  have ht := ENNReal.Tendsto.mul_const h (Or.inr (ENNReal.inv_ne_top.mpr hd.ne'))
  rw [zero_mul] at ht
  have hs := ht.const_add (normal {x | |x| < m} + normal {x | |x| < m})
  rw [add_zero] at hs
  filter_upwards [hab,hs.eventually (gt_mem_nhds hmu)] with n hn hh
  have hh' := (E n).bad_bound hn he hm (C n)
  rw [div_eq_mul_inv] at hh'
  exact hh'.trans_lt hh

assert_kernel_only offset_limit
end TetraStereo.Engine.RingSaddle.Profile.Block
