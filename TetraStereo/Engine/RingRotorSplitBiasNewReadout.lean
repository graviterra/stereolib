import TetraStereo.Engine.RingRotorSplitBiasNewTests

/-! # Coordinate consistency implies classification of strict threshold events -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open scoped symmDiff
variable {δ ε : ℝ} {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    {W : (n : ℕ) → ℝ → Measure (RangeData × Y n)} [∀ n d, IsProbabilityMeasure (W n d)]

def reads (W : (n : ℕ) → ℝ → Measure (RangeData × Y n)) :=
  ∀ c : Ioi (0:ℝ), ∀ u e : ℝ, 0 < u → 0 < e →
    ∀ᶠ n in atTop, ∃ f : Y n → ℝ, Measurable f ∧ ∀ d ∈ Icc (1:ℝ) 2,
      (W n d).real {p | u ≤ |f p.2 - p.1 c|} ≤ e

variable [IsProbabilityMeasure μ] {P : Process μ ℱ B}

def joint (P : Process μ ℱ B) (W : (n : ℕ) → ℝ → Measure (RangeData × Y n)) :=
  ∀ n d, d ∈ Icc (1:ℝ) 2 → (W n d).map Prod.fst = P.curveLaw d

omit [∀ n d, IsProbabilityMeasure (W n d)] in
theorem joint.bound (hw : joint P W) (n : ℕ) (hδ : δ ∈ Icc (1:ℝ) 2)
    {S : Set RangeData} (hm : MeasurableSet S) :
    (W n δ).real (Prod.fst ⁻¹' S) ≤ 2 * (P.curveLaw 1).real S := by
  rw [← map_measureReal_apply measurable_fst hm,hw n δ hδ]
  simpa using (P.upper_bound one_pos hδ.1 hm).trans
    (mul_le_mul_of_nonneg_right hδ.2 measureReal_nonneg)

theorem thin_left (ν : Measure RangeData) [IsProbabilityMeasure ν]
    (c : Ioi (0:ℝ)) (x : ℝ) (he : 0 < ε) :
    ∃ u > 0, ν.real {a | a c ∈ Ico (x-2*u) x} ≤ ε := by
  let r (n : ℕ) : ℝ := 1/(n+1:ℝ)
  let S (n : ℕ) := {a : RangeData | a c ∈ Ico (x-2*r n) x}
  have hm (n : ℕ) : MeasurableSet (S n) := (measurable_pi_apply c) measurableSet_Ico
  have ha : Antitone S := by
    intro n k h a h'
    have hr : r k ≤ r n := by
      unfold r
      gcongr
    exact ⟨by linarith [h'.1],h'.2⟩
  have hz : (⋂ n, S n) = ∅ := by
    ext a
    simp only [mem_iInter,notMem_empty,iff_false]
    intro h
    have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds
      (half_pos (sub_pos.mpr (h 0).2)))).exists
    linarith [(h n).1]
  have ht := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (hm n).nullMeasurableSet) ha ⟨0,measure_ne_top ν _⟩
  rw [hz,measure_empty] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))).exists
  exact ⟨r n,by unfold r; positivity,(ENNReal.toReal_mono
    ENNReal.ofReal_ne_top hn.le).trans_eq (ENNReal.toReal_ofReal he.le)⟩

theorem joint.threshold (hw : joint P W) (hr : reads W) (c : Ioi (0:ℝ)) (x : ℝ) :
    {a : RangeData | a c < x} ∈ testRing W := by
  refine ⟨measurableSet_lt (measurable_pi_apply c) measurable_const,fun e he => ?_⟩
  obtain ⟨u,hu,hb⟩ := thin_left (P.curveLaw 1) c x (show 0 < e/4 by positivity)
  filter_upwards [hr c u (e/2) hu (half_pos he)] with n hn
  obtain ⟨f,hf,hc⟩ := hn
  refine ⟨{y | f y < x-u},measurableSet_lt hf measurable_const,fun d hd => ?_⟩
  let S := {a : RangeData | a c ∈ Ico (x-2*u) x}
  have hm : MeasurableSet S := (measurable_pi_apply c) measurableSet_Ico
  have hs : errors {a : RangeData | a c < x} {y | f y < x-u} ⊆
      (Prod.fst ⁻¹' S) ∪ {p | u ≤ |f p.2 - p.1 c|} := by
    intro p
    contrapose!
    simp only [mem_union,not_or,errors_iff,mem_preimage,S,mem_setOf_eq,mem_Ico,not_le,abs_lt]
    intro h
    constructor
    · intro ha
      have h₁ : p.1 c < x-2*u := lt_of_not_ge (fun hh => h.1 ⟨hh,ha⟩)
      linarith [h.2.2]
    · intro hy
      linarith [h.2.1]
  refine (measureReal_mono hs).trans ((measureReal_union_le ..).trans ?_)
  linarith [hw.bound n hd hm,hc d hd]

assert_kernel_only joint.threshold
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
