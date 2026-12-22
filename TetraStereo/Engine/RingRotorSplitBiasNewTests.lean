import TetraStereo.Engine.RingRotorSplitBiasNewRegenerate

/-! # A ring of events that can be classified uniformly from a noisy panel -/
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

variable {S T : Set RangeData}

def errors {X : Type*} (S : Set RangeData) (U : Set X) : Set (RangeData × X) :=
  (Prod.fst ⁻¹' S) ∆ (Prod.snd ⁻¹' U)

theorem errors_iff {X : Type*} {U : Set X} (p : RangeData × X) :
    p ∉ errors S U ↔ (p.1 ∈ S ↔ p.2 ∈ U) := by
  simp only [errors,mem_symmDiff,mem_preimage]
  tauto

def testRing (W : (n : ℕ) → ℝ → Measure (RangeData × Y n)) : Set (Set RangeData) :=
  {S | MeasurableSet S ∧ ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∃ U : Set (Y n),
    MeasurableSet U ∧ ∀ d ∈ Icc (1:ℝ) 2, (W n d).real (errors S U) ≤ e}

omit [∀ n d, IsProbabilityMeasure (W n d)] in
theorem univ_test (W : (n : ℕ) → ℝ → Measure (RangeData × Y n)) :
    univ ∈ testRing W := by
  refine ⟨MeasurableSet.univ,fun e he => Eventually.of_forall fun n =>
    ⟨univ,MeasurableSet.univ,fun d _ => ?_⟩⟩
  simpa [errors] using he.le

omit [∀ n d, IsProbabilityMeasure (W n d)] in
theorem compl_test (h : S ∈ testRing W) : Sᶜ ∈ testRing W := by
  refine ⟨h.1.compl,fun e he => ?_⟩
  filter_upwards [h.2 e he] with n hn
  obtain ⟨U,hU,hc⟩ := hn
  refine ⟨Uᶜ,hU.compl,fun d hd => ?_⟩
  rw [show errors Sᶜ Uᶜ = errors S U by
    ext p; rw [← not_iff_not,errors_iff,errors_iff]; simp; tauto]
  exact hc d hd

theorem union_test (h : S ∈ testRing W) (k : T ∈ testRing W) : S ∪ T ∈ testRing W := by
  refine ⟨h.1.union k.1,fun e he => ?_⟩
  filter_upwards [h.2 (e/2) (half_pos he),k.2 (e/2) (half_pos he)] with n hn kn
  obtain ⟨U,hU,hc⟩ := hn
  obtain ⟨V,hV,hb⟩ := kn
  refine ⟨U ∪ V,hU.union hV,fun d hd => ?_⟩
  have hm : errors (S ∪ T) (U ∪ V) ⊆ errors S U ∪ errors T V := by
    intro p
    contrapose!
    simp only [mem_union,not_or,errors_iff]
    tauto
  exact (measureReal_mono hm).trans ((measureReal_union_le ..).trans
    ((add_le_add (hc d hd) (hb d hd)).trans_eq (add_halves e)))

theorem test_ring (W : (n : ℕ) → ℝ → Measure (RangeData × Y n))
    [∀ n d, IsProbabilityMeasure (W n d)] : IsSetRing (testRing W) := by
  refine ⟨by simpa using compl_test (univ_test W),fun _ _ => union_test,?_⟩
  intro S T hs ht
  simpa [sdiff_eq] using compl_test (union_test (compl_test hs) ht)

assert_kernel_only test_ring
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
