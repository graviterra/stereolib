import TetraStereo.Engine.RingRotorSplitMissingNecessity
import TetraStereo.Engine.RingRotorSplitMissingSimulation
import TetraStereo.Engine.RingRotorSplitBoundary

/-!
# One visible drift is necessary and sufficient for domination

The complete delayed observation retains the sampled state followed by
any parameter-independent Markov continuation. Results apply on the actual
position sequence, with its launch frame discarded.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing
open Launch Sampled Split GaussianBound

open Filter Topology

instance phase_prob (t : ℝ) (x : Initial) : IsProbabilityMeasure (phase t x) :=
  Measure.isProbabilityMeasure_map
    (μ := (channel (vGain t) x.2).prod (channel (qGain t) x.2))
    (show Measurable (restorePhase x.1 t) by unfold restorePhase; fun_prop).aemeasurable

variable {S : Schedule Unit} {t : ℝ} {A : Type} [MeasurableSpace A]
    (K : Kernel (ℝ × ℝ) A) [IsMarkovKernel K]

def future (t : ℝ) (K : Kernel (ℝ × ℝ) A) [IsMarkovKernel K] (x : Initial) :=
  (phase t x) ⊗ₘ K

theorem extend_phase (t : ℝ) : Dom (phase t) (future t K) :=
  ⟨Kernel.id ×ₖ K, inferInstance, fun _ => (Measure.compProd_eq_comp_prod _ _).symm⟩

theorem read_phase (t : ℝ) : Dom (future t K) (phase t) :=
  Dom.map measurable_fst fun _ => Measure.fst_compProd _ K

/-- The complete delayed future including its first state. The comparison
is strict whenever the numerical record dominates. -/
theorem Matched.full (h : Matched S t) :
    (Dom (record S) (future t K) ↔ S.a 0 = shear t ∧ S.visible ()) ∧
    (S.visible () → ¬ Dom (future t K) (record S)) := by
  refine ⟨⟨fun hd => h.necessary (hd.trans (read_phase K t)),?_⟩,?_⟩
  · exact fun ⟨hc,hv⟩ => (h.sufficient hc hv).trans (extend_phase K t)
  · exact fun hv hd => h.no_reverse hv ((extend_phase K t).trans hd)

/-- With known position, even the first frame suffices. -/
theorem known (q : ℝ) (ht : 0 < t) :
    dominates (single q t) (fun d => future t K (q,d)) ∧
    ¬ dominates (fun d => future t K (q,d)) (single q t) := by
  obtain ⟨hr,hn⟩ := strict_advantage q ht
  exact ⟨hr.trans ((extend_phase K t).restrict (fun d => (q,d))),
    fun hd => hn (((extend_phase K t).restrict (fun d => (q,d))).trans hd)⟩

/-- Incomparability also holds when the midpoint tail varies in step
length, as long as its bath amplitudes remain bounded. -/
theorem Matched.midpoint (h : Matched S t) (ha : S.a 0 = S.b 0)
    (htail : ∀ n, S.a (n+1) = S.b (n+1)) (hα : ∀ n, 0 ≤ S.decay () (n+1))
    {B : ℝ} (hb : 0 < B) (hσ : ∀ n, |S.noise () (n+1)| ≤ B) :
    ¬ Dom (record S) (future t K) ∧ ¬ Dom (future t K) (record S) := by
  obtain ⟨hf,hr⟩ := h.full K
  refine ⟨fun hd => ?_,hr (S.centered_visible () hb htail hα hσ)⟩
  linarith [h.split,bridge_variance_pos h.time,(hf.mp hd).1]

/-- Power-law tails give the full timing boundary, including equality. -/
theorem Matched.power (h : Matched S t) {p c C : ℝ}
    (hp : S.PowerClock p) (hc : 0 < c)
    (hg : ∀ n, c ≤ S.gain () n ^ 2 ∧ S.gain () n ^ 2 ≤ C) :
    Dom (record S) (future t K) ↔ S.a 0 = shear t ∧ p ≤ 1 / 2 := by
  rw [(h.full K).1,S.power_timing () hp hc hg]

theorem zero_log_rate {p : ℝ} (hp : S.PowerClock p) :
    Tendsto (fun n => (∑ k ∈ Finset.range n, Real.log (S.ratio k)) / (n : ℝ))
      atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hs := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hl).const_mul (-p)
  rw [mul_zero] at hs
  refine hs.congr fun n => ?_
  have he : ∀ k ∈ Finset.range n, S.ratio k ≠ 0 := by
    intro k _
    rw [hp]
    positivity
  rw [← Real.log_prod he, ← Schedule.memory, S.power_memory hp,
    Real.log_div one_ne_zero (by positivity), Real.log_one,Real.log_rpow (by positivity)]
  simp only [Function.comp_apply, one_mul, pow_one, add_neg_cancel_right]
  ring

assert_kernel_only Matched.full
assert_kernel_only known
assert_kernel_only Matched.midpoint
assert_kernel_only Matched.power
assert_kernel_only zero_log_rate
end TetraStereo.Engine.RingSaddle.Missing
