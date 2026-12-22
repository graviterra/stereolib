import TetraStereo.Engine.RingRotorSplitBiasNewNoSwitch

/-! # The exact no-turn probability under positive drift -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

theorem Process.noTurn_weight (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d)
    {g : BrownianPath → ℝ} (hg : Measurable[P.canonical.history c] g) :
    (∫ ω in vacant c d, g ω ∂P.law 0) = (c/d) * ∫ ω, g ω ∂P.law 0 := by
  have Q := P.canonical
  have hp := hc.trans hd
  have hm := hg.mono (Q.history_sub c) le_rfl
  have h : ((P.law 0).restrict (vacant c d)).map g =
      ENNReal.ofReal (c/d) • (P.law 0).map g := by
    ext A ha
    rw [Measure.map_apply hm ha,Measure.restrict_apply (hm ha),Measure.smul_apply,
      Measure.map_apply hm ha,smul_eq_mul]
    have hu := Q.poisson hc hd _ (hg ha) 0
    rw [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,exp_neg,
      exp_log (by positivity),inv_div,mul_comm] at hu
    have hf := congrArg ENNReal.ofReal hu
    rw [ENNReal.ofReal_mul (by positivity),ofReal_measureReal,ofReal_measureReal] at hf
    exact hf
  have he := congrArg (fun ν : Measure ℝ => ∫ z, z ∂ν) h
  dsimp only at he
  rw [integral_map hm.aemeasurable (by fun_prop),integral_smul_measure,
    integral_map hm.aemeasurable (by fun_prop),ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at he
  exact he

theorem Process.keep_meas (P : Process μ ℱ B) (hc : 0 < c) (d : ℝ) (hx : 0 < x) :
    Measurable[P.canonical.history c] (keepTerm c d x) := by
  have Q := P.canonical
  have hv : Measurable[Q.history c] (location atTime c) :=
    fun _ ha => ⟨Q.value_meas c ha,(Q.seen_value (Q.range_stop c)).known (Q.range_stop c) ha⟩
  have hm : Measurable[Q.history c] (scaled c x) := by
    have hl := (lap_rates_meas 0 (show 0 < x^2/2 by positivity)).comp (Q.restart hc).meas
    exact (((measurable_const.mul (measurable_const.mul (hv.sub_const c)).exp).mul hl).div_const _)
  have hu : MeasurableSet[Q.history c] (finishUp atTime c) :=
    ⟨Q.up_meas c,(Q.seen_mark c).known (Q.range_stop c) (measurableSet_singleton 1)⟩
  exact hm.sub (measurable_const.mul (hm.indicator hu.compl))

theorem Process.keep_mass (P : Process μ ℱ B) (hc : 0 < c) (d : ℝ) (hx : 0 < x) :
    (∫ ω, keepTerm c d x ω ∂P.law 0) = 1/x - edge x (d-c) * (signError (2*x*c)/x) := by
  have Q := P.canonical
  have hu : MeasurableSet[switchData atTime c] (finishUp atTime c) := by
    rw [show finishUp atTime c = endingHigh atTime c by
      ext ω; simp only [finishUp,endingHigh,orientation,mem_setOf_eq]
      constructor <;> intro h <;> linarith]
    exact endingHigh_data _ _
  have hm := Q.up_meas c
  have hi := P.scaled_i hc hx
  have ht := P.scaled_mass hc hx MeasurableSet.univ
  rw [setIntegral_univ,probReal_univ] at ht
  unfold keepTerm
  rw [integral_sub hi ((hi.indicator hm.compl).const_mul _),integral_const_mul,
    integral_indicator hm.compl, ht,P.scaled_switch hc hx hu.compl,measureReal_def,
    P.drift_stopped hc.le (Q.data_sub _ _ hu.compl),← measureReal_def,Q.tilt_down hc hx.ne']

theorem Process.noTurn_law (P : Process μ ℱ B) (hc : 0 < c) (hd : c < d) (hx : 0 < x) :
    (P.law x).real (vacant c d) =
      edge x c / edge x d * (1 - edge x (d-c) * signError (2*x*c)) := by
  have hp := hc.trans hd
  have h := P.vacant_mass hc hd hx
  rw [integral_congr_ae (P.vacant_scaled hc hd hx),integral_const_mul,
    P.noTurn_weight hc hd (P.keep_meas hc d hx), P.keep_mass hc d hx] at h
  rw [← div_left_inj' hx.ne',← h]
  field_simp

assert_kernel_only Process.noTurn_law
end TetraStereo.Engine.RingSaddle.Wiener
