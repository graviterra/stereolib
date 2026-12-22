import TetraStereo.Engine.RingRotorSplitStorageOverlap

/-! # Accumulating usable width without independent success events -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
open Filter
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable (E : ℕ → Set X) (s : ℕ → ℝ) (B : ℝ)
open Classical

def earned (n : ℕ) (x : X) : ℝ :=
  ∑ j ∈ Finset.range n, (E j).indicator (fun _ => s j) x

def waiting (n : ℕ) := {x | earned E s n x ≤ B}

def capped (n : ℕ) (x : X) :=
  min (s n) 1 * (waiting E s B n ∩ E n).indicator (1 : X → ℝ) x

lemma waiting_meas (hm : ∀ n, MeasurableSet (E n)) (n : ℕ) :
    MeasurableSet (waiting E s B n) :=
  measurableSet_le (Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.indicator (hm _)) measurable_const

omit [MeasurableSpace X] in
lemma capped_le (hs : ∀ n, 0 ≤ s n) (n : ℕ) (x : X) :
    ∑ j ∈ Finset.range n, capped E s B j x ≤ earned E s n x := by
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : x ∈ E j
  · rw [capped,indicator_of_mem h]
    by_cases h' : x ∈ waiting E s B j
    · rw [indicator_of_mem (show x ∈ waiting E s B j ∩ E j from ⟨h',h⟩),Pi.one_apply,mul_one]
      exact min_le_left _ _
    · simp [h',hs]
  · simp [capped,h]

omit [MeasurableSpace X] in
lemma capped_limit (hs : ∀ n, 0 ≤ s n) (hb : 0 ≤ B) (n : ℕ) (x : X) :
    ∑ j ∈ Finset.range n, capped E s B j x ≤ B+1 := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : x ∈ waiting E s B n ∩ E n
    · have he : earned E s n x ≤ B := h.1
      rw [capped,indicator_of_mem h,Pi.one_apply,mul_one]
      exact add_le_add ((capped_le E s B hs n x).trans he) (min_le_right _ _)
    · simpa only [capped,indicator_of_notMem h,mul_zero,add_zero] using ih

lemma capped_bound (hs : ∀ n, 0 ≤ s n) (hb : 0 ≤ B)
    (hm : ∀ n, MeasurableSet (E n)) (N : ℕ) :
    (∑ n ∈ Finset.range N, min (s n) 1 * μ.real (waiting E s B n ∩ E n)) ≤ B+1 := by
  have hr n := (waiting_meas E s B hm n).inter (hm n)
  have hi n : Integrable (capped E s B n) μ :=
    ((integrable_const _).indicator (hr n)).const_mul _
  have h := integral_mono (integrable_finset_sum (Finset.range N) (fun n _ => hi n))
    (integrable_const (B+1)) (fun x => capped_limit E s B hs hb N x)
  rw [integral_finset_sum _ (fun n _ => hi n),integral_const,probReal_univ,one_smul] at h
  simpa only [capped,integral_const_mul,integral_indicator_one (hr _)] using h

theorem spending (hs : ∀ n, 0 ≤ s n) (hb : 0 ≤ B)
    (hm : ∀ n, MeasurableSet (E n)) (hd : ¬ Summable s)
    (hp : ∀ p : ℝ, 0 < p → ∃ c > 0, ∀ n, 0 < s n →
      p ≤ μ.real (waiting E s B n) → c ≤ μ.real (waiting E s B n ∩ E n)) :
    ∀ᵐ x ∂μ, ∃ n, B < earned E s n x := by
  let bad := {x | ¬ ∃ n, B < earned E s n x}
  rw [ae_iff]
  change μ bad = 0
  by_contra hn
  have h₀ : 0 < μ.real bad := ENNReal.toReal_pos hn (measure_ne_top _ _)
  obtain ⟨c,hc,h⟩ := hp _ h₀
  have hsum : Summable (fun n => min (s n) 1) := by
    refine summable_of_sum_range_le (fun n => le_min (hs _) zero_le_one)
      (c := (B+1)/c) (fun N => ?_)
    rw [le_div_iff₀ hc,Finset.sum_mul]
    refine le_trans ?_ (capped_bound μ E s B hs hb hm N)
    apply Finset.sum_le_sum
    intro n _
    rcases (hs n).eq_or_lt with hz|hz
    · simp [← hz]
    refine mul_le_mul_of_nonneg_left (h n hz ?_) (le_min (hs _) zero_le_one)
    exact measureReal_mono (show bad ⊆ waiting E s B n from
      fun _ hx => le_of_not_gt fun h₁ => hx ⟨n,h₁⟩)
  apply hd
  apply hsum.congr_atTop
  filter_upwards [hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact min_eq_left (le_of_lt ((min_lt_iff.mp hn).resolve_right (lt_irrefl _)))

assert_kernel_only capped_bound
assert_kernel_only spending
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
