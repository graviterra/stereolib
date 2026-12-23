import TetraStereo.Engine.RingRotorSplitDriftPairProduct

/-! # Relative finite-window likelihood for two arbitrary ordered signed drifts -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t c x q : ℝ}

variable {y : ℝ}

def comparisonKernel (B : ℝ → Ω → ℝ) (c x y : ℝ) (ω : Ω) :=
  exp ((y-x)*location B c ω) * shiftedPair B c ((y^2-x^2)/2) ((y^2-x^2)/2) (x^2/2) ω

theorem Process.comparison_tilt (P : Process μ ℱ B) (hc : 0 < c)
    (hxy : |x| ≤ |y|) {A : Set Ω} (ha : MeasurableSet[curveData B c] A) :
    (∫ ω in A, terminal B y c ω ∂μ) =
      ∫ ω in A, terminal B x c ω * comparisonKernel B c x y ω ∂μ := by
  apply (P.curve_test_iff hc _ _).mpr _ A ha
  intro E hE
  obtain ⟨V,hV,he⟩ := P.read_location hc
  have hZ : Measurable[switchData B c] (fun ω => exp (y*V ω)) := (measurable_const.mul hV).exp
  have hb : ∀ᵐ ω ∂μ, ‖exp (y*V ω)‖ ≤ exp (|y| * c) := by
    filter_upwards [he] with ω hw
    rw [← hw,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (P.value_bound hc.le ω) (abs_nonneg _)
  have hs : 0 ≤ (y^2-x^2)/2 :=
    div_nonneg (sub_nonneg.mpr (sq_le_sq.mpr hxy)) (by norm_num)
  have h := P.duration_shift hc hs hs (by positivity : 0 ≤ x^2/2) hZ hb hE
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · filter_upwards [ae_restrict_of_ae he] with ω hw
    rw [← hw,location,terminal,weight,pairedDuration,finalDuration,← exp_add]
    congr 1
    ring
  · filter_upwards [ae_restrict_of_ae he] with ω hw
    rw [← hw,comparisonKernel,location,terminal,weight,pairedDuration,finalDuration,
      mul_right_comm,← mul_assoc,← exp_add,← exp_add]
    congr 2
    ring

theorem Process.comparison_mass (P : Process μ ℱ B) (hc : 0 < c)
    (hxy : |x| ≤ |y|) {A : Set BrownianPath} (ha : MeasurableSet[curveData atTime c] A) :
    (P.law y).real A = ∫ ω in A, comparisonKernel atTime c x y ω ∂P.law x := by
  have Q := P.canonical
  have hv : Measurable[Q.history c] (location atTime c) :=
    fun _ h => ⟨Q.value_meas c h,(Q.seen_value (Q.range_stop c)).known (Q.range_stop c) h⟩
  have hs : 0 ≤ (y^2-x^2)/2 :=
    div_nonneg (sub_nonneg.mpr (sq_le_sq.mpr hxy)) (by norm_num)
  have hg : Measurable[Q.history c] (comparisonKernel atTime c x y) :=
    (measurable_const.mul hv).exp.mul
      ((Q.shift_seen hc hs (by positivity : 0 ≤ x^2/2) _).mono (Q.data_sub c) le_rfl)
  rw [measureReal_def,P.drift_stopped hc.le (Q.curve_le_history c _ ha),
    ← measureReal_def,Q.tilt_real hc.le,P.drift_test hc hg ha,Q.comparison_tilt hc hxy ha]

assert_kernel_only Process.comparison_mass
end TetraStereo.Engine.RingSaddle.Wiener
