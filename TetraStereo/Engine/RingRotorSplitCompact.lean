import TetraStereo.Engine.RingRotorSplitInfinite
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Bounded prefix information implies an exact Gaussian experiment

An exponential tilt has an explicit second moment under any reference
launch. Cauchy-Schwarz gives a uniform square bound on probabilities
of prefix events. Decreasing cylinders transfer the bound to compact
sets, and inner regularity gives absolute continuity of the full laws.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

section Test
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  {P : ℝ → Measure A} {s : A → ℝ} {j : ℝ}

def relativeTilt (d u j y : ℝ) : ℝ≥0∞ := tilt (d-u) j (y-j*u)

@[fun_prop] theorem relative_meas (d u j : ℝ) : Measurable (relativeTilt d u j) := by
  unfold relativeTilt
  fun_prop

theorem GaussianExperiment.relative (h : GaussianExperiment P s j) (d u : ℝ) :
    P d = (P u).withDensity (fun y => relativeTilt d u j (s y)) := by
  have hs := h.meas
  rw [h.density d,h.density u,← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp only [Pi.mul_apply,relativeTilt,tilt,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  congr 2
  ring

theorem relative_square (d u j y : ℝ) :
    relativeTilt d u j y ^ 2 = ENNReal.ofReal (Real.exp ((d-u)^2*j)) *
      relativeTilt (2*d-u) u j y := by
  simp only [sq,relativeTilt,tilt,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  congr 2
  ring

variable [∀ d, IsProbabilityMeasure (P d)]

theorem GaussianExperiment.second_moment (h : GaussianExperiment P s j) (d u : ℝ) :
    ∫⁻ y, relativeTilt d u j (s y) ^ 2 ∂P u = ENNReal.ofReal (Real.exp ((d-u)^2*j)) := by
  have hs := h.meas
  have hm := measure_univ (μ := P (2*d-u))
  rw [h.relative _ u,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at hm
  simp_rw [relative_square]
  rw [lintegral_const_mul _ (by fun_prop),hm,mul_one]

private theorem sq_root (z : ℝ≥0∞) : (z ^ (1 / 2 : ℝ)) ^ 2 = z := by
  rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
  norm_num

/-- The same estimate controls events and the loss of information
under a measurable reduction of the experiment. -/
theorem GaussianExperiment.test_bound (h : GaussianExperiment P s j) (d u : ℝ)
    {g : A → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, g y ∂P d)^2 ≤ ENNReal.ofReal (Real.exp ((d-u)^2*j)) * ∫⁻ y, g y ^ 2 ∂P u := by
  have hf : Measurable (fun y => relativeTilt d u j (s y)) := (relative_meas d u j).comp h.meas
  rw [h.relative d u,lintegral_withDensity_eq_lintegral_mul _ hf hg]
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (P u) Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  have hh' := pow_le_pow_left₀ (zero_le _) hh 2
  simpa only [mul_pow,sq_root,ENNReal.rpow_two,Function.comp_apply,h.second_moment] using hh'

theorem GaussianExperiment.event_bound (h : GaussianExperiment P s j) (d u : ℝ)
    {U : Set A} (hU : MeasurableSet U) :
    (P d U)^2 ≤ ENNReal.ofReal (Real.exp ((d-u)^2*j)) * P u U := by
  have he : ∀ y, (U.indicator (1 : A → ℝ≥0∞) y)^2 = U.indicator 1 y := by
    intro y
    by_cases hy : y ∈ U <;> simp [hy]
  have ht := h.test_bound d u (g := U.indicator 1) (measurable_one.indicator hU)
  simpa only [he,lintegral_indicator_one hU] using ht

/-- Randomized postprocessing by a fixed Markov kernel cannot
increase the information of a Gaussian experiment. -/
theorem GaussianExperiment.dominates_le (h : GaussianExperiment P s j)
    {Q : ℝ → Measure B} {t : B → ℝ} {i : ℝ}
    (k : GaussianExperiment Q t i) (hd : dominates P Q) : i ≤ j := by
  obtain ⟨κ,hκ,he⟩ := hd
  haveI hp (d : ℝ) : IsProbabilityMeasure (Q d) := by rw [← he d]; infer_instance
  let g := fun y => relativeTilt 1 0 i (t y)
  have hg : Measurable g := (relative_meas ..).comp k.meas
  have h₂ : ∫⁻ y, g y ^ 2 ∂Q 0 = ENNReal.ofReal (Real.exp i) := by
    simpa only [sub_zero,one_pow,one_mul] using k.second_moment 1 0
  have h₁ : ∫⁻ y, g y ∂Q 1 = ENNReal.ofReal (Real.exp i) := by
    rw [k.relative 1 0,lintegral_withDensity_eq_lintegral_mul _ hg hg]
    simpa only [sq,Pi.mul_apply] using h₂
  have hf := h.test_bound 1 0 (hg.lintegral_kernel (κ := κ))
  have ha : (∫⁻ x, ∫⁻ y, g y ∂κ x ∂P 1) = ENNReal.ofReal (Real.exp i) := by
    rw [← Measure.lintegral_bind κ.aemeasurable hg.aemeasurable]
    change (∫⁻ y, g y ∂(κ ∘ₘ P 1)) = _
    rw [he,h₁]
  have hb : (∫⁻ x, (∫⁻ y, g y ∂κ x)^2 ∂P 0) ≤ ENNReal.ofReal (Real.exp i) := by
    rw [← h₂,← he 0]
    rw [Measure.lintegral_bind κ.aemeasurable (hg.pow_const _).aemeasurable]
    apply lintegral_mono
    intro x
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (κ x) Real.HolderConjugate.two_two
      (measurable_one : Measurable (1 : B → ℝ≥0∞)).aemeasurable hg.aemeasurable
    have hh' := pow_le_pow_left₀ (zero_le _) hh 2
    simp only [mul_pow,sq_root,ENNReal.rpow_two] at hh'
    simpa using hh'
  have ht := hf.trans (mul_le_mul_right hb _)
  simp only [ha,sub_zero,one_pow,one_mul] at ht
  simp only [sq,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,Real.exp_le_exp] at ht
  linarith

/-- Exact Blackwell order for Gaussian experiments on standard Borel outputs. -/
theorem GaussianExperiment.dominates_iff [StandardBorelSpace B] [Nonempty B]
    {Q : ℝ → Measure B} [IsProbabilityMeasure (Q 0)] {t : B → ℝ} {i : ℝ}
    (h : GaussianExperiment P s j) (k : GaussianExperiment Q t i) :
    dominates P Q ↔ i ≤ j :=
  ⟨h.dominates_le k,h.compare k⟩

theorem GaussianExperiment.map_le (h : GaussianExperiment P s j)
    {F : A → B} (hf : Measurable F) {t : B → ℝ} {i : ℝ}
    (k : GaussianExperiment (fun d => (P d).map F) t i) : i ≤ j :=
  h.dominates_le k (dominates.map hf (fun _ => rfl))

end Test

/-- The cylindrical hull of a compact set is measurable at a finite time. -/
def hull (K : Set Record) (n : ℕ) := (cut n) ⁻¹' (cut n '' K)

@[fun_prop] theorem cut_cont (n : ℕ) : Continuous (cut n) := by
  apply continuous_pi
  intro i
  by_cases h : i < n
  · simpa [cut,h] using (continuous_apply i : Continuous fun y : Record => y i)
  · simp only [cut,if_neg h]
    exact continuous_const

theorem cut_comp {m n : ℕ} (hmn : m ≤ n) : cut m ∘ cut n = cut m := by
  funext y i
  by_cases h : i < m
  · simp [cut,h,h.trans_le hmn]
  · simp [cut,h]

theorem hull_anti (K : Set Record) : Antitone (hull K) := by
  intro m n hmn y hy
  obtain ⟨z,hz,he⟩ := hy
  refine ⟨z,hz,?_⟩
  have hf : (cut m ∘ cut n) z = (cut m ∘ cut n) y := congrArg (cut m) he
  rwa [cut_comp hmn] at hf

theorem hull_inter {K : Set Record} (hk : IsCompact K) : (⋂ n, hull K n) = K := by
  ext y
  rw [mem_iInter]
  refine ⟨fun hy => ?_,fun h n => ⟨y,h,rfl⟩⟩
  have hh : ∀ n, ∃ z ∈ K, cut n z = cut n y := hy
  choose z hz he using hh
  refine hk.isClosed.mem_of_tendsto (f := z) (x := y) (b := atTop) ?_ (Eventually.of_forall hz)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  simpa [cut,hn] using (congrFun (he n) i).symm

theorem hull_limit {K : Set Record} (hk : IsCompact K) (μ : Measure Record)
    [IsProbabilityMeasure μ] : Tendsto (fun n => μ (hull K n)) atTop (𝓝 (μ K)) := by
  have hm (n : ℕ) : MeasurableSet (hull K n) :=
    (hk.image (cut_cont n)).measurableSet.preimage (cut_meas n)
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hm n).nullMeasurableSet) (hull_anti K) ⟨0,measure_ne_top μ _⟩
  rw [hull_inter hk] at ht
  exact ht

variable {P : ℝ → Measure Record} [∀ d, IsProbabilityMeasure (P d)]
  {s : ℕ → Record → ℝ} {j : ℕ → ℝ} {J : ℝ}

theorem prefixes.monotone (h : prefixes P s j) : Monotone j := by
  intro m n hmn
  haveI hp (d : ℝ) : IsProbabilityMeasure ((P d).map (cut n)) :=
    Measure.isProbabilityMeasure_map (cut_meas n).aemeasurable
  apply (h n).map_le (cut_meas m) (t := s m)
  simp_rw [Measure.map_map (cut_meas m) (cut_meas n),cut_comp hmn]
  exact h m

theorem prefixes.compact_bound (h : prefixes P s j) (hj : ∀ n, j n ≤ J)
    (d u : ℝ) {K : Set Record} (hk : IsCompact K) :
    (P d K)^2 ≤ ENNReal.ofReal (Real.exp ((d-u)^2*J)) * P u K := by
  apply le_of_tendsto_of_tendsto' (ENNReal.Tendsto.pow (hull_limit hk (P d)))
    (((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _).comp
      (hull_limit hk (P u)))
  intro n
  haveI hp (a : ℝ) : IsProbabilityMeasure ((P a).map (cut n)) :=
    Measure.isProbabilityMeasure_map (cut_meas n).aemeasurable
  have he := (h n).event_bound d u (hk.image (cut_cont n)).measurableSet
  simp only [Measure.map_apply (cut_meas n) (hk.image (cut_cont n)).measurableSet] at he
  exact he.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hj n) (sq_nonneg _)))) _)

theorem prefixes.absolute (h : prefixes P s j) (hj : ∀ n, j n ≤ J) (d u : ℝ) :
    P d ≪ P u := by
  apply Measure.AbsolutelyContinuous.mk
  intro U hU hu
  rw [hU.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top (P d) U)]
  apply nonpos_iff_eq_zero.mp
  refine iSup_le (fun K => iSup_le (fun hk => iSup_le (fun hK => ?_)))
  have hb := h.compact_bound hj d u hK
  rw [measure_mono_null hk hu,mul_zero] at hb
  exact (sq_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hb)).le

/-- A finite limiting information suffices, including zero information. -/
theorem prefixes.of_limit (h : prefixes P s j) (hj : Tendsto j atTop (𝓝 J)) :
    GaussianExperiment P (terminal P J) J := by
  have hb := h.monotone.ge_of_tendsto hj
  exact h.experiment hj (fun d => h.absolute hb d 0) (h.absolute hb 0 1)

/-- Uniformly bounded finite information produces an exact experiment
at the supremum, with no hypotheses on individual noise levels. -/
theorem prefixes.bounded_experiment (h : prefixes P s j) (hj : ∀ n, j n ≤ J) :
    GaussianExperiment P (terminal P (⨆ n, j n)) (⨆ n, j n) :=
  h.of_limit (tendsto_atTop_ciSup h.monotone ⟨J,by rintro _ ⟨n,rfl⟩; exact hj n⟩)

theorem prefixes.bounded_iff (h : prefixes P s j) :
    BddAbove (range j) ↔ ∃ t I, GaussianExperiment P t I := by
  constructor
  · rintro ⟨J,hJ⟩
    exact ⟨_,_,h.bounded_experiment (J := J) (fun n => hJ ⟨n,rfl⟩)⟩
  · rintro ⟨t,I,he⟩
    refine ⟨I,?_⟩
    rintro _ ⟨n,rfl⟩
    exact he.map_le (cut_meas n) (h n)

assert_kernel_only cut_cont
assert_kernel_only cut_comp
assert_kernel_only hull_anti
assert_kernel_only hull_inter
assert_kernel_only hull_limit
assert_kernel_only prefixes.monotone
assert_kernel_only prefixes.compact_bound
assert_kernel_only prefixes.absolute
assert_kernel_only prefixes.of_limit
assert_kernel_only prefixes.bounded_experiment
assert_kernel_only prefixes.bounded_iff

assert_kernel_only GaussianExperiment.relative
assert_kernel_only GaussianExperiment.second_moment
assert_kernel_only GaussianExperiment.test_bound
assert_kernel_only GaussianExperiment.event_bound
assert_kernel_only GaussianExperiment.dominates_le
assert_kernel_only GaussianExperiment.dominates_iff
assert_kernel_only GaussianExperiment.map_le
end TetraStereo.Engine.RingSaddle.Launch
end
