import TetraStereo.Engine.RingRotorSplitBiasNewLikelihood
import Mathlib.Probability.Distributions.Exponential

/-! # The observed terminal offset is exponential at twice the drift rate -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x c : ℝ}

def observedOffset (ω : BrownianPath) :=
  limsup (fun n => horizon n - topAt atTime (horizon n) ω) atTop

theorem offset_seen : Measurable[entireCurve] observedOffset :=
  Measurable.limsup (f := fun n ω => horizon n - topAt atTime (horizon n) ω)
    fun n => measurable_const.sub (entireCurve_le.mp le_rfl _ (horizon_pos n))

theorem Process.offset_eq (P : Process μ ℱ B) (hx : 0 < x) :
    observedOffset =ᵐ[P.law x] shortfall := by
  filter_upwards [P.saturates hx] with ω hw
  obtain ⟨K,_,h⟩ := hw
  apply Tendsto.limsup_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [horizon_limit.eventually (eventually_ge_atTop K)] with n hn
  rw [(h _ hn).2.2,sub_sub_cancel]

theorem Process.offset_window (P : Process μ ℱ B) (hx : 0 < x) (hc : 0 < c)
    (ht : 0 ≤ t) (htc : t ≤ c) :
    (P.law x).real (over atTime c (c-t)) = edge x t / edge x c := by
  have Q := P.canonical
  have hm : Measurable[curveData atTime c] (topAt atTime c) :=
    Extrema.observed_le.mp (show curveData atTime c ≤ curveData atTime c from le_rfl)
      c ⟨hc,le_rfl⟩
  have hA : MeasurableSet[Q.history c] (over atTime c (c-t)) :=
    Q.curve_le_history c _ (measurableSet_lt measurable_const hm)
  rw [measureReal_def,P.drift_stopped hc.le hA,← measureReal_def,Q.tilt_real hc.le,
    Q.tilted_tail hc ⟨sub_nonneg.mpr htc,sub_le_self _ ht⟩ hx.ne']
  rw [← mul_div_mul_left (edge x t) (edge x c) (exp_pos (2*x*c)).ne']
  unfold edge
  rw [mul_sub (exp _),mul_sub (exp _),mul_one,← exp_add,← exp_add,add_neg_cancel,exp_zero,
    show 2*x*c + -(2*x*t) = 2*x*(c-t) by ring]

theorem Process.offset_limit (P : Process μ ℱ B) (hx : 0 < x) (t : ℝ) :
    Tendsto (fun n => (P.law x).real (over atTime (horizon n) (horizon n-t))) atTop
      (𝓝 ((P.law x).real (observedOffset ⁻¹' Iio t))) := by
  have hA (n : ℕ) : MeasurableSet (over atTime (horizon n) (horizon n-t)) :=
    measurableSet_lt measurable_const (P.canonical.high_meas _)
  have hE := (offset_seen.mono P.whole_sub le_rfl) (measurableSet_Iio (a := t))
  simp_rw [← integral_indicator_one (hA _),← integral_indicator_one hE]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (measurable_one.indicator (hA n)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with ω
    simp only [indicator]
    split <;> simp
  filter_upwards [P.saturates hx,P.offset_eq hx] with ω hw he
  obtain ⟨K,_,h⟩ := hw
  apply tendsto_const_nhds.congr'
  filter_upwards [horizon_limit.eventually (eventually_ge_atTop K)] with n hn
  simp only [indicator,over,mem_preimage,mem_Iio,mem_setOf_eq,he,(h _ hn).2.2,
    sub_lt_sub_iff_left]

theorem Process.offset_law (P : Process μ ℱ B) (hx : 0 < x) :
    (P.law x).map observedOffset = expMeasure (2*x) := by
  have hm := offset_seen.mono P.whole_sub le_rfl
  have hx' : 0 < 2*x := by positivity
  letI := Measure.isProbabilityMeasure_map (μ := P.law x) hm.aemeasurable
  letI := isProbabilityMeasure_expMeasure hx'
  letI : NoAtoms (expMeasure (2*x)) := by unfold expMeasure gammaMeasure; infer_instance
  apply Measure.ext_of_Ici
  intro t
  rw [← compl_Iio,← measureReal_eq_measureReal_iff,probReal_compl_eq_one_sub measurableSet_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio,measureReal_congr
      (Iio_ae_eq_Iic (μ := expMeasure (2*x))),← cdf_eq_real,cdf_expMeasure_eq hx',
    measureReal_def,Measure.map_apply hm measurableSet_Iio,← measureReal_def]
  congr 1
  refine tendsto_nhds_unique (P.offset_limit hx t) ?_
  split
  · rename_i ht
    have he := (tendsto_const_nhds (x := edge x t)).div (edge_limit hx) one_ne_zero
    rw [div_one] at he
    apply he.congr'
    filter_upwards [horizon_limit.eventually (eventually_ge_atTop t)] with n hn
    exact (P.offset_window hx (horizon_pos n) ht hn).symm
  · rename_i ht
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun n => ?_
    symm
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    apply measure_mono_null _ (ae_iff.mp (P.drift_path x))
    intro ω hw hp
    have hh := (P.canonical.top_mem (horizon_pos n).le hp).2
    change horizon n - t < topAt atTime (horizon n) ω at hw
    linarith [not_le.mp ht]

theorem Process.shortfall_law (P : Process μ ℱ B) (hx : 0 < x) :
    (P.law x).map shortfall = expMeasure (2*x) :=
  (Measure.map_congr (P.offset_eq hx)).symm.trans (P.offset_law hx)

assert_kernel_only Process.shortfall_law
end TetraStereo.Engine.RingSaddle.Wiener
