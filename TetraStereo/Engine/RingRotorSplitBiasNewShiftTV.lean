import TetraStereo.Engine.RingRotorSplitBiasNewPerturb

/-! # Gaussian shifts in finite dimensions in the event convention for total variation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open Launch Launch.FiniteShift
variable [IsProbabilityMeasure μ] {ε : ℝ} {P : Process μ ℱ B}
  {I : Type} [Fintype I] {q : I → Ioi (0:ℝ)} {σ : ℝ}

theorem pdf_bound (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1/2 := by
  have hp : (2:ℝ) ≤ √(2*π) := (le_sqrt (by norm_num) (by positivity)).mpr
    (by linarith [two_le_pi])
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)))).trans ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hp

theorem normal_shift_bound {x : ℝ} (hx : 0 ≤ x) :
    1 - 2*normalCDF (-x/2) ≤ x/2 := by
  have hi : normalCDF 0 - normalCDF (-x/2) ≤ x/4 := by
    unfold normalCDF
    rw [← measureReal_diff (Iic_subset_Iic.mpr (show -x/2 ≤ 0 by linarith)) measurableSet_Iic,
      Iic_diff_Iic,measureReal_def,normal,gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
    apply (integral_mono (integrable_gaussianPDFReal 0 1).restrict
      (integrable_const (1/2:ℝ)) pdf_bound).trans
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,
      max_eq_left (show 0 ≤ 0 - -x/2 by linarith)]
    linarith
  linarith [normalCDF_zero]

theorem risk_bound {A : Type} [MeasurableSpace A] {U V : Measure A}
    [IsProbabilityMeasure V] (h : OptimalError U V ε) {E : Set A} (he : MeasurableSet E) :
    V.real E - U.real E ≤ 1 - 2*ε := by
  have hb := h.bound (E.indicator 1)
    ((measurable_const (a := (1:ℝ))).indicator he)
    (fun x => by by_cases hx : x ∈ E <;> simp [hx])
  unfold SplitTime.signRisk at hb
  have hh : (fun x => 1 - E.indicator (1 : A → ℝ) x) = Eᶜ.indicator 1 := by
    ext a
    by_cases ha : a ∈ E <;> simp [ha]
  rw [hh,integral_indicator_one he.compl,integral_indicator_one he,
    probReal_compl_eq_one_sub he] at hb
  linarith

theorem shift_tv (h : I → ℝ) {E : Set (I → ℝ)} (he : MeasurableSet E) :
    |(law h 1).real E - (standard I).real E| ≤ √(energy h)/2 := by
  have ht := (experiment h).testing 0 1
  rw [law_zero,sub_zero,abs_one,neg_one_mul] at ht
  haveI : IsProbabilityMeasure (law h 1) := (experiment h).prob 1
  have hb := normal_shift_bound (sqrt_nonneg (energy h))
  exact abs_sub_le_iff.mpr ⟨(risk_bound ht he).trans hb,(risk_bound ht.symm he).trans hb⟩

assert_kernel_only shift_tv
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
