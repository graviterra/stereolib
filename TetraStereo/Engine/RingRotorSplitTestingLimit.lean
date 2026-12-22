import TetraStereo.Engine.RingRotorSplitTesting

/-!
# Consistency of finite-record tests

The experiments need not be nested and their observation spaces may vary.
The result quantifies over all measurable randomized tests, separately
controlling both conditional errors. No infinite-record law is required.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch
open MeasureTheory ProbabilityTheory Set SplitTime Filter
open scoped ENNReal Topology

theorem normalCDF_pos (z : ℝ) : 0 < normalCDF z := by
  apply ENNReal.toReal_pos _ (measure_ne_top normal _)
  intro hz
  have h := gaussianReal_absolutelyContinuous' 0 one_ne_zero hz
  simp [Real.volume_Iic] at h

theorem normalCDF_mono : Monotone normalCDF :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem normalCDF_atBot : Tendsto normalCDF atBot (𝓝 0) := by
  haveI : NoAtoms normal := noAtoms_gaussianReal one_ne_zero
  have hu : Tendsto (fun x => normal.real (Ici x)) atBot (𝓝 (normal.real univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top normal _)).comp (tendsto_measure_Ici_atBot normal)
  rw [probReal_univ] at hu
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hu
  rw [sub_self] at ht
  refine ht.congr' (Eventually.of_forall fun z => ?_)
  have hc := measureReal_add_measureReal_compl (μ := normal) (measurableSet_Iio (a := z))
  rw [compl_Iio, probReal_univ, measureReal_def normal (Iio z), measure_congr Iio_ae_eq_Iic] at hc
  exact sub_eq_of_eq_add hc.symm

/-- The sharp average and minimax error for standardized separation v-u. -/
def testingError (u v j : ℝ) := normalCDF (-|v-u| * Real.sqrt j/2)

theorem testingError_antitone (u v : ℝ) : Antitone (testingError u v) := by
  intro x y h
  exact normalCDF_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt h) (neg_nonpos.mpr (abs_nonneg _)))
    (by norm_num))

theorem testingError_zero_iff {u v : ℝ} (huv : u ≠ v) (j : ℕ → ℝ) :
    Tendsto (fun n => testingError u v (j n)) atTop (𝓝 0) ↔ Tendsto j atTop atTop := by
  constructor
  · intro ht
    refine tendsto_atTop.2 fun b => ?_
    have hp : 0 < testingError u v b := normalCDF_pos _
    filter_upwards [ht.eventually (gt_mem_nhds hp)] with n hn
    exact le_of_not_gt fun h => (not_le_of_gt hn) (testingError_antitone u v h.le)
  · intro ht
    have hn : -|v-u| < 0 := neg_neg_of_pos (abs_pos.mpr (sub_ne_zero.mpr huv.symm))
    exact normalCDF_atBot.comp
      (((Real.tendsto_sqrt_atTop.comp ht).const_mul_atTop_of_neg hn).atBot_div_const
        (by norm_num : (0 : ℝ) < 2))

variable {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]

/-- At each horizon a rule p n gives the probability of choosing v. -/
def ConsistentTests (P : ∀ n, ℝ → Measure (A n)) (u v : ℝ) : Prop :=
  ∃ p : ∀ n, A n → ℝ,
    (∀ n, Measurable (p n)) ∧ (∀ n y, p n y ∈ Icc (0:ℝ) 1) ∧
    Tendsto (fun n => ∫ y, p n y ∂P n u) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ y, 1 - p n y ∂P n v) atTop (𝓝 0)

theorem consistent_iff {P : ∀ n, ℝ → Measure (A n)} {s : ∀ n, A n → ℝ} {j : ℕ → ℝ}
    (h : ∀ n, GaussianExperiment (P n) (s n) (j n)) {u v : ℝ} (huv : u ≠ v) :
    ConsistentTests P u v ↔ Tendsto j atTop atTop := by
  rw [← testingError_zero_iff huv]
  have opt (n : ℕ) : OptimalError (P n u) (P n v) (testingError u v (j n)) :=
    (h n).testing u v
  constructor
  · rintro ⟨p,hp,hb,hu,hv⟩
    have hm := hu.max hv
    rw [max_self] at hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun n => (normalCDF_pos _).le) (fun n => (opt n).max_bound (hp n) (hb n))
  · intro ht
    choose p hp hb hu hv using fun n => (opt n).attain
    refine ⟨p,hp,hb,?_,?_⟩
    · simpa only [hu] using ht
    · simpa only [hv] using ht


/-- Pairwise consistency of finite position tests, with arbitrary schedules
at different horizons, is equivalent to divergence of Fisher information. -/
theorem Scheme.consistent_iff (M : Scheme) {xs : ℕ → Schedule} (h : ∀ n, valid (xs n))
    (q : ℝ) {u v : ℝ} (huv : u ≠ v) :
    ConsistentTests (A := fun _ => Record) (fun n => M.positions (xs n) q) u v ↔
      Tendsto (fun n => M.information (xs n) q u) atTop atTop := by
  simp only [M.information_eq (h _) q u]
  exact Launch.consistent_iff (A := fun _ => Record) (fun n => M.forced (h n) q) huv

/-- Positive average-error floor, explicit and uniform over every finite
horizon and decision rule. Only the first added variance needs to be positive. -/
theorem Scheme.testing_floor (M : Scheme) {a : ℕ → ℝ × ℝ} (ha : ∀ i, 0 ≤ (a i).2)
    (h₀ : 0 < (a 0).2) (q u v : ℝ) :
    let r := testingError u v (M.a^2 + (a 0).1^2/(a 0).2)
    0 < r ∧ ∀ n (p : Record → ℝ), Measurable p → (∀ y, p y ∈ Icc (0:ℝ) 1) →
      r ≤ signRisk (M.positions (segment a 0 n) q v) (M.positions (segment a 0 n) q u) p := by
  refine ⟨normalCDF_pos _, fun n p hp hb => ?_⟩
  exact (testingError_antitone u v (ceiling ha h₀ M.a n)).trans
    (((M.forced (segment_valid ha 0 n) q).testing u v).bound p hp hb)

assert_kernel_only normalCDF_pos
assert_kernel_only normalCDF_atBot
assert_kernel_only testingError_zero_iff
assert_kernel_only consistent_iff
assert_kernel_only Scheme.consistent_iff
assert_kernel_only Scheme.testing_floor
end TetraStereo.Engine.RingSaddle.Launch
