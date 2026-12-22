import TetraStereo.Engine.RingRotorSplitBiasNewIdentify
import Mathlib.Probability.Kernel.CondDistrib

/-! # Conditional distribution of the time of the ultimate minimum -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x : ℝ}

theorem Process.minimum_meas (P : Process μ ℱ B) (hx : 0 < x) :
    AEMeasurable minimumTime (P.law x) := by
  apply aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun n => observedEarly (horizon n))
  · exact fun n => ((P.early_history (horizon_pos n)).mono (P.canonical.history_sub _) le_rfl).aemeasurable
  filter_upwards [P.minimum_eventual hx] with ω hw
  exact tendsto_const_nhds.congr' (hw.mono fun _ h => h.symm)

theorem Process.minimum_pos (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, 0 ≤ minimumTime ω := by
  filter_upwards [P.minimum_eventual hx,ae_all_iff.mpr
    (fun n => P.early_record x (horizon_pos n))] with ω hw he
  obtain ⟨n,hn⟩ := hw.exists
  exact (he n).2.1.trans_eq hn

theorem Process.conditional_pos (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, ∀ᵐ z ∂condDistrib minimumTime rangeCurve (P.law x) (rangeCurve ω), 0 ≤ z := by
  let f := (Iio (0:ℝ)).indicator (fun _ => (1:ℝ))
  have hf : StronglyMeasurable f := (measurable_const.indicator measurableSet_Iio).stronglyMeasurable
  have hz : (fun ω => f (minimumTime ω)) =ᵐ[P.law x] 0 := by
    filter_upwards [P.minimum_pos hx] with ω hw
    simp [f,hw.not_gt]
  have hm := rangeCurve_meas.mono P.whole_sub le_rfl
  have hh := condExp_ae_eq_integral_condDistrib hm (P.minimum_meas hx) hf
    (integrable_zero _ _ _ |>.congr hz.symm)
  have hu := hh.symm.trans (condExp_congr_ae hz)
  rw [condExp_zero] at hu
  filter_upwards [hu] with ω hw
  simp only [f,integral_indicator measurableSet_Iio,setIntegral_const,
    smul_eq_mul,mul_one,Pi.zero_apply] at hw
  rw [ae_iff]
  simp only [not_le]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hw

theorem Process.conditional_modes (P : Process μ ℱ B) (hx : 0 < x) (hs : 0 < s) :
    ∀ᵐ ω ∂P.law x,
      (∫ z, exp (-(s*z)) ∂condDistrib minimumTime rangeCurve (P.law x) (rangeCurve ω)) =
        lap (minimumMeans x ω) s := by
  have h := P.minimum_meas hx
  have hi : Integrable (fun ω => exp (-(s*minimumTime ω))) (P.law x) := by
    apply Integrable.of_bound (aemeasurable_const.mul h).neg.exp.aestronglyMeasurable 1
    filter_upwards [P.minimum_pos hx] with ω hw
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hs.le hw)
  have hh := condExp_ae_eq_integral_condDistrib
    (rangeCurve_meas.mono P.whole_sub le_rfl) h
    (f := fun z => exp (-(s*z))) (by fun_prop) hi
  rw [← entire_comap] at hh
  filter_upwards [hh,P.minimum_modes hx hs] with ω hw hm
  exact hw.symm.trans hm.2

/-- Actual conditional distribution, using independent Exp(1) coordinates
scaled by the reciprocal rates. The means at k=0 are zero. The r index
runs through precisely the set of turns on the observed trajectory. -/
theorem Process.minimum_law (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x,
      condDistrib minimumTime rangeCurve (P.law x) (rangeCurve ω) =
        (ExponentialStream.law (switches ω × ℕ)).map
          (ExponentialStream.arrival (minimumMeans x ω)) := by
  have hall := ae_all_iff.mpr fun n : {n : ℕ // 0 < n} =>
    P.conditional_modes hx (Nat.cast_pos.mpr n.property)
  filter_upwards [P.full_list hx,P.conditional_pos hx,P.minimum_modes hx one_pos,hall]
    with ω hw hp hm hh
  obtain ⟨n,_,_,_,he⟩ := hw.exists
  have hc : (switches ω).Countable := he ▸ countable_range _
  letI := hc.to_subtype
  refine ExponentialStream.identify ?_ hm.1 hp (fun n hn => hh ⟨n,hn⟩)
  intro i
  have hi := modes_pos (fun r : switches ω => (r:ℝ)) i
  unfold minimumMeans tiltedMeans
  positivity

assert_kernel_only Process.minimum_law
end TetraStereo.Engine.RingSaddle.Wiener
