import TetraStereo.Engine.RingRotorSplitForced
import TetraStereo.Engine.RingRotorSplitTimeBias

/-!
# Exact testing error from finite positions

A rule p gives the probability of choosing the second launch v. The two
conditional errors can be equalized while minimizing their sum. This gives
both equal-prior and minimax risks, even for zero information.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Set SplitTime Filter
open scoped ENNReal NNReal

/-- Distribution function of the standard normal. -/
def normalCDF (z : ℝ) := normal.real (Iic z)

private theorem open_tail (z : ℝ) : normal.real (Iio z) = normalCDF z := by
  haveI : NoAtoms normal := noAtoms_gaussianReal one_ne_zero
  unfold normalCDF
  rw [measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]

theorem normalCDF_zero : normalCDF 0 = 1/2 := by
  have hn : normal.map (fun x => -x) = normal := by
    simp only [normal, gaussianReal_map_neg, neg_zero]
  have he : normal.real (Iic (0 : ℝ))ᶜ = normalCDF 0 := by
    rw [compl_Iic, ← open_tail, measureReal_def, measureReal_def]
    conv => lhs; rw [← hn, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    simp
  have hsum := measureReal_add_measureReal_compl (μ := normal)
    (measurableSet_Iic (a := (0 : ℝ)))
  rw [probReal_univ, he] at hsum
  unfold normalCDF at *
  linarith

private theorem normal_scale {j : ℝ} (hj : 0 ≤ j) (m : ℝ) :
    normal.map (fun x => m + Real.sqrt j * x) = gaussianReal m j.toNNReal := by
  have he : (⟨Real.sqrt j ^ 2, sq_nonneg _⟩ : ℝ≥0) = j.toNNReal :=
    NNReal.eq (by simp [Real.sq_sqrt hj, Real.coe_toNNReal _ hj])
  change normal.map ((m + ·) ∘ (Real.sqrt j * ·)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), normal, gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one, he]

variable {A : Type} [MeasurableSpace A]
variable {P : ℝ → Measure A} {s : A → ℝ} {j : ℝ}

theorem GaussianExperiment.prob (h : GaussianExperiment P s j) (d : ℝ) :
    IsProbabilityMeasure (P d) := by
  haveI : IsProbabilityMeasure ((P d).map s) := by rw [h.statistic]; infer_instance
  exact Measure.isProbabilityMeasure_of_map s

/-- The likelihood ratio between any two launches on the observation space. -/
theorem GaussianExperiment.ratio (h : GaussianExperiment P s j) (u v : ℝ) :
    P v = (P u).withDensity (fun y =>
      ENNReal.ofReal (Real.exp ((v-u)*(s y - j*(u+v)/2)))) := by
  have hs := h.meas
  rw [h.density v, h.density u,
    ← withDensity_mul _ (f := fun y => tilt u j (s y)) ((tilt_meas u j).comp hs) (by fun_prop)]
  congr 1
  funext y
  simp only [Pi.mul_apply, tilt,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

/-- For ordered alternatives the optimal test decides v above this threshold. -/
def upper (s : A → ℝ) (j u v : ℝ) := s ⁻¹' Ioi (j*(u+v)/2)

theorem GaussianExperiment.upper_optimal (h : GaussianExperiment P s j)
    {u v : ℝ} (huv : u ≤ v) {p : A → ℝ} (hp : Measurable p)
    (hb : ∀ y, p y ∈ Icc (0:ℝ) 1) :
    signRisk (P v) (P u) ((upper s j u v).indicator 1) ≤ signRisk (P v) (P u) p := by
  haveI := h.prob u
  haveI := h.prob v
  have hs := h.meas
  apply optimal_bit (measurableSet_Ioi.preimage hs) _ (h.ratio u v) _ hp hb
  · fun_prop
  · exact Eventually.of_forall fun y =>
      ⟨fun ht => mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr (le_of_lt ht)),
       fun ht => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv)
          (sub_nonpos.mpr (le_of_not_gt ht))⟩


private theorem GaussianExperiment.scaled (h : GaussianExperiment P s j)
    (d : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    (P d).real (s ⁻¹' E) = normal.real ((fun x => j*d + Real.sqrt j*x) ⁻¹' E) := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply h.meas hE, h.statistic,
    ← normal_scale h.nonneg, Measure.map_apply (by fun_prop) hE]

theorem GaussianExperiment.upper_errors (h : GaussianExperiment P s j) (hj : 0 < j)
    (u v : ℝ) :
    (P u).real (upper s j u v) = normalCDF (-(v-u)*Real.sqrt j/2) ∧
    (P v).real (upper s j u v)ᶜ = normalCDF (-(v-u)*Real.sqrt j/2) := by
  have hp := Real.sqrt_pos.mpr hj
  have he := Real.sq_sqrt hj.le
  have hn : normal.map (fun x => -x) = normal := by
    simp only [normal, gaussianReal_map_neg, neg_zero]
  unfold upper
  rw [← preimage_compl, compl_Ioi, h.scaled u measurableSet_Ioi, h.scaled v measurableSet_Iic]
  constructor
  · rw [← open_tail, measureReal_def, measureReal_def]
    conv => rhs; rw [← hn, Measure.map_apply (by fun_prop) measurableSet_Iio]
    congr 2
    ext x
    simp only [mem_preimage, mem_Ioi, mem_Iio]
    conv => rhs; rw [← mul_lt_mul_iff_right₀ hp]
    constructor <;> intro hx <;> nlinarith [congrArg (fun t => u*t) he,
      congrArg (fun t => v*t) he]
  · unfold normalCDF
    congr 1
    ext x
    simp only [mem_preimage, mem_Iic]
    conv => rhs; rw [← mul_le_mul_iff_right₀ hp]
    constructor <;> intro hx <;> nlinarith [congrArg (fun t => u*t) he,
      congrArg (fun t => v*t) he]

/-- Equalized conditional errors together with the matching lower bound on
average error for every randomized rule. This certifies both Bayes (equal
priors) and minimax optimality. The rule p predicts the second law. -/
structure OptimalError (μ ν : Measure A) (r : ℝ) : Prop where
  attain : ∃ p : A → ℝ, Measurable p ∧ (∀ y, p y ∈ Icc (0:ℝ) 1) ∧
    (∫ y, p y ∂μ) = r ∧ (∫ y, 1 - p y ∂ν) = r
  bound : ∀ p : A → ℝ, Measurable p → (∀ y, p y ∈ Icc (0:ℝ) 1) →
    r ≤ signRisk ν μ p

omit [MeasurableSpace A] in
private theorem flip_bound {p : A → ℝ} (hb : ∀ y, p y ∈ Icc (0:ℝ) 1) :
    ∀ y, 1 - p y ∈ Icc (0:ℝ) 1 :=
  fun y => ⟨sub_nonneg.mpr (hb y).2, sub_le_self _ (hb y).1⟩

theorem OptimalError.symm {μ ν : Measure A} {r : ℝ} (h : OptimalError μ ν r) :
    OptimalError ν μ r := by
  constructor
  · obtain ⟨p,hp,hb,hu,hv⟩ := h.attain
    refine ⟨fun y => 1 - p y, measurable_const.sub hp, flip_bound hb, hv, ?_⟩
    simpa only [sub_sub_cancel] using hu
  · intro p hp hb
    have hi := h.bound (fun y => 1 - p y) (measurable_const.sub hp) (flip_bound hb)
    simp only [signRisk, sub_sub_cancel] at hi ⊢
    rwa [add_comm] at hi

theorem OptimalError.max_bound {μ ν : Measure A} {r : ℝ} (h : OptimalError μ ν r)
    {p : A → ℝ} (hp : Measurable p) (hb : ∀ y, p y ∈ Icc (0:ℝ) 1) :
    r ≤ max (∫ y, p y ∂μ) (∫ y, 1 - p y ∂ν) := by
  apply (h.bound p hp hb).trans
  unfold signRisk
  generalize (∫ y, p y ∂μ) = x
  generalize (∫ y, 1 - p y ∂ν) = y
  linarith [le_max_left x y, le_max_right x y]


private theorem GaussianExperiment.testing_le (h : GaussianExperiment P s j)
    {u v : ℝ} (huv : u ≤ v) :
    OptimalError (P u) (P v) (normalCDF (-(v-u)*Real.sqrt j/2)) := by
  haveI := h.prob u
  haveI := h.prob v
  have hE : MeasurableSet (upper s j u v) := measurableSet_Ioi.preimage h.meas
  have hc : (fun y => 1 - (upper s j u v).indicator (1 : A → ℝ) y) =
      (upper s j u v)ᶜ.indicator 1 := by rw [indicator_compl]; rfl
  rcases h.nonneg.eq_or_lt with hj|hj
  · subst j
    simp only [Real.sqrt_zero, mul_zero, zero_div, normalCDF_zero]
    constructor
    · refine ⟨fun _ => 1/2, measurable_const, fun _ => by norm_num, ?_, ?_⟩ <;> norm_num
    · intro p hp hb
      apply le_trans _ (h.upper_optimal huv hp hb)
      rw [signRisk, hc, integral_indicator_one hE.compl, integral_indicator_one hE,
        upper, ← preimage_compl, compl_Ioi, h.scaled u measurableSet_Ioi,
        h.scaled v measurableSet_Iic]
      norm_num [Set.preimage, probReal_univ]
  · obtain ⟨hu,hv⟩ := h.upper_errors hj u v
    constructor
    · refine ⟨(upper s j u v).indicator 1,
        (measurable_const (a := (1 : ℝ))).indicator hE, fun y => ?_, ?_, ?_⟩
      · by_cases hy : y ∈ upper s j u v <;> simp [hy]
      · rwa [integral_indicator_one hE]
      · rwa [hc, integral_indicator_one hE.compl]
    · intro p hp hb
      apply le_trans _ (h.upper_optimal huv hp hb)
      rw [reflected_risk hE (hv.trans hu.symm), hv]

theorem GaussianExperiment.testing (h : GaussianExperiment P s j) (u v : ℝ) :
    OptimalError (P u) (P v) (normalCDF (-|v-u| * Real.sqrt j/2)) := by
  rcases le_total u v with huv|hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact h.testing_le huv
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact (h.testing_le hvu).symm

/-- On all observed positions at a known initial position, with arbitrary
Borel kicks, u and v are initial velocities in units of the bath scale. -/
theorem Scheme.testing (M : Scheme) {xs : Schedule} (h : valid xs) (q u v : ℝ) :
    OptimalError (M.positions xs q u) (M.positions xs q v)
      (normalCDF (-|v-u| * Real.sqrt (M.information xs q u)/2)) := by
  rw [M.information_eq h]
  exact (M.forced h q).testing u v

assert_kernel_only normalCDF_zero
assert_kernel_only GaussianExperiment.ratio
assert_kernel_only GaussianExperiment.upper_errors
assert_kernel_only GaussianExperiment.upper_optimal
assert_kernel_only OptimalError.max_bound
assert_kernel_only GaussianExperiment.testing
assert_kernel_only Scheme.testing
end TetraStereo.Engine.RingSaddle.Launch
