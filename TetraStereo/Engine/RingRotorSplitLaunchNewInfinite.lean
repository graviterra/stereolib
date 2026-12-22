import TetraStereo.Engine.RingRotorSplitLaunchNewFinite
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-!
# Passing optimal testing errors to the full position record

A Hahn decomposition attains the best randomized risk by a deterministic
event. Density of finite cylinders in the symmetric-difference metric then
passes every uniform finite lower bound to the full experiment.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Split

open MeasureTheory SplitTime Set Filter
open scoped Topology

namespace Decision

variable {X : Type} [MeasurableSpace X]

/-- The probability of choosing the wrong launch with equal prior weights. -/
def risks (P Q : Measure X) : Set ℝ :=
  {r | ∃ p : X → ℝ, Measurable p ∧ (∀ x, p x ∈ Icc (0 : ℝ) 1) ∧ signRisk Q P p = r}

theorem event_mem (P Q : Measure X) {E : Set X} (hE : MeasurableSet E) :
    (Q.real Eᶜ + P.real E) / 2 ∈ risks P Q := by
  refine ⟨E.indicator 1, (measurable_const (a := (1 : ℝ))).indicator hE, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ E <;> simp [hx]
  · have hc : (fun x => 1 - E.indicator (1 : X → ℝ) x) = Eᶜ.indicator 1 := by
      rw [indicator_compl]; rfl
    rw [signRisk, hc, integral_indicator_one hE.compl, integral_indicator_one hE]

variable {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Deterministic attainment even though the competing rules can randomize. -/
theorem hahn_least {E : Set X} (h : IsHahnDecomposition P Q E) :
    IsLeast (risks P Q) ((Q.real Eᶜ + P.real E) / 2) := by
  let R := P.restrict E + Q.restrict Eᶜ
  have hP : R ≤ P := (add_le_add le_rfl h.ge_on_compl).trans_eq
    (Measure.restrict_add_restrict_compl h.measurableSet)
  have hQ : R ≤ Q := (add_le_add h.le_on le_rfl).trans_eq
    (Measure.restrict_add_restrict_compl h.measurableSet)
  have hr : R.real univ = Q.real Eᶜ + P.real E := by
    unfold R
    rw [measureReal_add_apply, add_comm]
    simp [measureReal_def]
  refine ⟨event_mem P Q h.measurableSet, ?_⟩
  rintro _ ⟨p, hp, hb, rfl⟩
  have hi (μ : Measure X) [IsFiniteMeasure μ] : Integrable p μ :=
    Integrable.of_bound hp.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
      exact (hb x).2)
  have hq (μ : Measure X) [IsFiniteMeasure μ] :
      Integrable (fun x => 1 - p x) μ := (integrable_const _).sub (hi μ)
  rw [signRisk, ← hr]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ = (∫ x, 1 - p x ∂R) + ∫ x, p x ∂R := by
      rw [integral_sub (integrable_const _) (hi R), integral_const, smul_eq_mul, mul_one,
        sub_add_cancel]
    _ ≤ _ := add_le_add
      (integral_mono_measure hQ (ae_of_all _ fun x => sub_nonneg.mpr (hb x).2) (hq Q))
      (integral_mono_measure hP (ae_of_all _ fun x => (hb x).1) (hi P))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- Restricting the data cannot improve an attainable randomized error. -/
theorem pullback {Y : Type} [MeasurableSpace Y] {f : X → Y} (hf : Measurable f)
    {r : ℝ} (h : Launch.OptimalError (P.map f) (Q.map f) r) :
    r ∈ risks P Q := by
  obtain ⟨p, hp, hb, h₀, h₁⟩ := h.attain
  refine ⟨p ∘ f, hp.comp hf, fun x => hb (f x), ?_⟩
  rw [integral_map hf.aemeasurable hp.aestronglyMeasurable] at h₀
  rw [integral_map hf.aemeasurable (show Measurable (fun y => 1 - p y)
    by fun_prop).aestronglyMeasurable] at h₁
  simp only [signRisk, Function.comp_apply, h₁, h₀]
  ring

private lemma sub_continuous {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ν ≤ μ) : Continuous (fun s : MeasuredSets μ => ν.real s) := by
  let f : MeasuredSets μ → MeasuredSets ν := fun s => ⟨s.1, s.2⟩
  have hf : LipschitzWith 1 f := by
    intro s t
    rw [ENNReal.coe_one, one_mul]
    exact Measure.le_iff'.mp h _
  exact (MeasuredSets.lipschitzWith_measureReal (μ := ν)).continuous.comp hf.continuous

/-- The least risk vanishes precisely for singular laws. -/
theorem zero_iff {r : ℝ} (h : IsLeast (risks P Q) r) :
    r = 0 ↔ P ⟂ₘ Q := by
  obtain ⟨E, hE⟩ := exists_isHahnDecomposition P Q
  have he := h.unique (hahn_least hE)
  have h₁ : 0 ≤ P.real E := measureReal_nonneg
  have h₂ : 0 ≤ Q.real Eᶜ := measureReal_nonneg
  constructor
  · intro hr
    refine ⟨E, hE.measurableSet, ?_, ?_⟩
    · exact (measureReal_eq_zero_iff (measure_ne_top P E)).mp (by linarith)
    · exact (measureReal_eq_zero_iff (measure_ne_top Q Eᶜ)).mp (by linarith)
  · rintro ⟨U, hu, hp, hq⟩
    have hh := h.2 (event_mem P Q hu)
    rw [measureReal_def, measureReal_def, hp, hq] at hh
    simp only [ENNReal.toReal_zero, add_zero, zero_div] at hh
    linarith

section Path
variable {ι : Type} {μ ν : Measure (ℕ → ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem cylinder_bound {r : ℝ}
    (h : ∀ n : ℕ, ∀ A, MeasurableSet A →
      r ≤ (ν.real (frames (n+1) ⁻¹' A)ᶜ + μ.real (frames (n+1) ⁻¹' A)) / 2)
    {E : Set (ℕ → ι → ℝ)} (hE : MeasurableSet E) :
    r ≤ (ν.real Eᶜ + μ.real E) / 2 := by
  let T := MeasuredSets (μ + ν)
  have hp := sub_continuous (show μ ≤ μ + ν from
    Measure.le_iff'.mpr fun s => by simp [Measure.add_apply])
  have hq := sub_continuous (show ν ≤ μ + ν from
    Measure.le_iff'.mpr fun s => by simp [Measure.add_apply])
  have hc : IsClosed {s : T | r ≤ (ν.real univ - ν.real s + μ.real s) / 2} :=
    isClosed_le continuous_const (((continuous_const.sub hq).add hp).div_const _)
  have hd := dense_of_generateFrom_isSetRing (μ := μ + ν)
    (isSetRing_measurableCylinders (α := fun _ : ℕ => ι → ℝ))
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _), by simp⟩ generateFrom_measurableCylinders.symm
  rw [measureReal_compl hE]
  refine closure_minimal ?_ hc (hd ⟨E, hE⟩)
  intro s hs
  obtain ⟨I, U, hU, he⟩ := (mem_measurableCylinders _).mp hs
  let N := I.sup id
  have hi (i : I) : i.val < N+1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)
  let g := fun q : Fin (N+1) → ι → ℝ => fun i : I => q ⟨i.val, hi i⟩
  have hg : Measurable g := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hh := h N _ (hU.preimage hg)
  change r ≤ (ν.real univ - ν.real (s : Set _) + μ.real (s : Set _)) / 2
  rw [he]
  rw [measureReal_compl ((hU.preimage hg).preimage (measurable_frames _))] at hh
  exact hh

/-- For any two position-record laws, an antitone sequence of exact prefix
errors converges to the attained minimum over every measurable path test. -/
theorem prefix_limit {e : ℕ → ℝ} (he : Antitone e)
    (ho : ∀ n : ℕ, Launch.OptimalError (μ.map (frames (n+1))) (ν.map (frames (n+1))) (e n)) :
    IsLeast (risks μ ν) (⨅ n, e n) ∧ Tendsto e atTop (𝓝 (⨅ n, e n)) := by
  obtain ⟨E, hE⟩ := exists_isHahnDecomposition μ ν
  have best := hahn_least hE
  have hi (n) := best.2 (pullback (measurable_frames _) (ho n))
  have hb : BddBelow (range e) := ⟨_, forall_mem_range.mpr hi⟩
  refine ⟨?_, tendsto_atTop_ciInf he hb⟩
  have hu : (⨅ n, e n) ≤ (ν.real Eᶜ + μ.real E) / 2 := by
    refine cylinder_bound ?_ hE.measurableSet
    intro n A hA
    have ht := (ho n).bound (A.indicator 1)
      ((measurable_const (a := (1 : ℝ))).indicator hA) (fun y => by
        by_cases hy : y ∈ A <;> simp [hy])
    have hc : (fun y => 1 - A.indicator (1 : (Fin (n+1) → ι → ℝ) → ℝ) y) =
        Aᶜ.indicator 1 := by rw [indicator_compl]; rfl
    rw [signRisk, hc, integral_indicator_one hA.compl, integral_indicator_one hA,
      map_measureReal_apply (measurable_frames _) hA.compl,
      map_measureReal_apply (measurable_frames _) hA, preimage_compl] at ht
    exact (ciInf_le hb n).trans ht
  rw [le_antisymm hu (le_ciInf hi)]
  exact best

end Path

assert_kernel_only hahn_least
assert_kernel_only zero_iff
assert_kernel_only prefix_limit

end Decision

namespace Schedule

variable {ι : Type} [Fintype ι] (S : Schedule ι) (x y : Phase ι)

/-- Optimal error at horizon n+1 in the explicit physical parametrization. -/
def prefixRisk (n : ℕ) := Launch.normalCDF (-Real.sqrt (S.separationSq x y n) / 2)

theorem separation_mono : Monotone (S.separationSq x y) := by
  intro n m h
  unfold separationSq
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ => sq_nonneg _)

theorem prefixRisk_antitone : Antitone (S.prefixRisk x y) := by
  intro n m h
  exact measureReal_mono (Iic_subset_Iic.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (Real.sqrt_le_sqrt (S.separation_mono x y h))) (by norm_num)))

/-- The entire record has an attained optimal equal-prior error. It is the
limit of the explicit finite errors, and is zero exactly when the visible
coordinates distinguish the two launches. -/
theorem exact_record_limit (hm : S.Regular) :
    IsLeast (Decision.risks (S.law x) (S.law y)) (⨅ n, S.prefixRisk x y n) ∧
    Tendsto (S.prefixRisk x y) atTop (𝓝 (⨅ n, S.prefixRisk x y n)) ∧
    ((⨅ n, S.prefixRisk x y n) = 0 ↔ ∃ i, S.visible i ∧ S.theta x i ≠ S.theta y i) := by
  haveI hx : IsProbabilityMeasure (S.law x) :=
    Measure.isProbabilityMeasure_map (S.measurable_positions x hm).aemeasurable
  haveI hy : IsProbabilityMeasure (S.law y) :=
    Measure.isProbabilityMeasure_map (S.measurable_positions y hm).aemeasurable
  obtain ⟨h, ht⟩ := Decision.prefix_limit (μ := S.law x) (ν := S.law y)
    (S.prefixRisk_antitone x y) (S.exact_position_error x y hm)
  refine ⟨h, ht, ?_⟩
  rw [Decision.zero_iff h, (S.classification x y hm).2]
  have hd (i : ι) : S.delta x y i = S.theta x i - S.theta y i := by
    unfold delta theta
    ring
  simp only [hd, sub_ne_zero]

assert_kernel_only separation_mono
assert_kernel_only prefixRisk_antitone
assert_kernel_only exact_record_limit
end Schedule
end TetraStereo.Engine.RingSaddle.Split
end
