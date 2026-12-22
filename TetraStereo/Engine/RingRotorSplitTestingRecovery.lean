import TetraStereo.Engine.RingRotorSplitTestingLimit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# One almost-sure decoder for the whole family of launches

An unbounded collection of finite experiments suffices. They may share all
their randomness. A deterministic selection of horizons makes the two tail
probabilities summable, uniformly in the unknown velocity.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  {P : ℝ → Measure A} {F : ℕ → A → B} {s : ℕ → B → ℝ} {j : ℕ → ℝ}

private theorem gaussian_tails {f : A → B} (hf : Measurable f) {t : B → ℝ} {i : ℝ}
    (h : GaussianExperiment (fun d => (P d).map f) t i) (hi : 0 < i) (d e : ℝ) (he : 0 < e) :
    (P d) {y | d+e < t (f y)/i} = ENNReal.ofReal (testingError 0 (2*e) i) ∧
    (P d) {y | t (f y)/i ≤ d-e} = ENNReal.ofReal (testingError 0 (2*e) i) := by
  have hu := (h.upper_errors hi d (d+2*e)).1
  have hl := (h.upper_errors hi (d-2*e) d).2
  change ((P d).map f).real _ = _ at hu hl
  haveI := h.prob d
  haveI := Measure.isProbabilityMeasure_of_map (μ := P d) f
  rw [upper, measureReal_def,
    Measure.map_apply hf (measurableSet_Ioi.preimage h.meas)] at hu
  rw [upper, ← preimage_compl, compl_Ioi, measureReal_def,
    Measure.map_apply hf (measurableSet_Iic.preimage h.meas)] at hl
  have eq₁ : {y | d+e < t (f y)/i} = f ⁻¹' (t ⁻¹' Ioi (i*(d+(d+2*e))/2)) := by
    ext y
    simp only [mem_setOf_eq, mem_preimage, mem_Ioi, lt_div_iff₀ hi]
    ring_nf
  have eq₂ : {y | t (f y)/i ≤ d-e} = f ⁻¹' (t ⁻¹' Iic (i*((d-2*e)+d)/2)) := by
    ext y
    simp only [mem_setOf_eq, mem_preimage, mem_Iic, div_le_iff₀ hi]
    ring_nf
  rw [eq₁, eq₂, testingError, sub_zero, abs_of_pos (by positivity : 0 < 2*e)]
  rw [show d+2*e-d = 2*e by ring] at hu
  rw [sub_sub_cancel] at hl
  exact ⟨by rw [← hu, ENNReal.ofReal_toReal (measure_ne_top (P d) _)],
    by rw [← hl, ENNReal.ofReal_toReal (measure_ne_top (P d) _)]⟩

private theorem select_scales (hj : ∀ b, ∃ n, b ≤ j n) {e : ℝ} (he : 0 < e) :
    ∃ n, 0 < j n ∧ testingError 0 (2*e) (j n) < e := by
  have ht := (testingError_zero_iff (by positivity : (0:ℝ) ≠ 2*e) (fun n => n)).mpr
    tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,hs⟩ := ((ht.eventually (gt_mem_nhds he)).and (eventually_gt_atTop 0)).exists
  obtain ⟨n,hn⟩ := hj k
  exact ⟨n,lt_of_lt_of_le (by exact_mod_cast hs) hn,
    lt_of_le_of_lt (testingError_antitone _ _ hn) hk⟩

/-- A single measurable decoder works for every parameter. Neither
independence across horizons nor monotonicity of j is assumed. -/
theorem recovery_of_unbounded (hf : ∀ n, Measurable (F n))
    (h : ∀ n, GaussianExperiment (fun d => (P d).map (F n)) (s n) (j n))
    (hj : ∀ b, ∃ n, b ≤ j n) :
    ∃ D : A → ℝ, Measurable D ∧ ∀ d, ∀ᵐ y ∂P d, D y = d := by
  let e := fun k : ℕ => ((1:ℝ)/2)^k
  have he (k : ℕ) : 0 < e k := by unfold e; positivity
  have hs : Summable e := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  choose n hn hb using fun k => select_scales hj (he k)
  let X := fun k y => s (n k) (F (n k) y) / j (n k)
  have hm (k : ℕ) : Measurable (X k) := ((h (n k)).meas.comp (hf _)).div_const _
  refine ⟨fun y => limsup (fun k => X k y) atTop, Measurable.limsup hm, fun d => ?_⟩
  have hp (k : ℕ) := gaussian_tails (hf (n k)) (h (n k)) (hn k) d (e k) (he k)
  have hu : (∑' k, P d {y | d + e k < X k y}) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum fun k => (hp k).1.le.trans (ENNReal.ofReal_le_ofReal (hb k).le))
  have hl : (∑' k, P d {y | X k y ≤ d - e k}) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum fun k => (hp k).2.le.trans (ENNReal.ofReal_le_ofReal (hb k).le))
  filter_upwards [ae_eventually_notMem hu, ae_eventually_notMem hl] with y hy hz
  have ht : Tendsto (fun k => X k y) atTop (𝓝 d) := by
    have ht₁ := (tendsto_const_nhds (x := d)).sub hs.tendsto_atTop_zero
    have ht₂ := (tendsto_const_nhds (x := d)).add hs.tendsto_atTop_zero
    rw [sub_zero] at ht₁
    rw [add_zero] at ht₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht₁ ht₂
      (hz.mono fun _ h => (not_le.mp h).le) (hy.mono fun _ h => not_lt.mp h)
  exact ht.limsup_eq

theorem singular_of_unbounded (hf : ∀ n, Measurable (F n))
    (h : ∀ n, GaussianExperiment (fun d => (P d).map (F n)) (s n) (j n))
    (hj : ∀ b, ∃ n, b ≤ j n) {u v : ℝ} (huv : u ≠ v) :
    P u ⟂ₘ P v := by
  obtain ⟨D,hD,hd⟩ := recovery_of_unbounded hf h hj
  refine ⟨{y | D y = v}, measurableSet_eq_fun hD measurable_const, ?_, ae_iff.mp (hd v)⟩
  apply measure_mono_null _ (ae_iff.mp (hd u))
  exact fun y hy he => huv (he.symm.trans hy)

assert_kernel_only recovery_of_unbounded
assert_kernel_only singular_of_unbounded
end TetraStereo.Engine.RingSaddle.Launch
