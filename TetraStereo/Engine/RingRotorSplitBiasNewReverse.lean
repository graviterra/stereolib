import TetraStereo.Engine.RingRotorSplitBiasNewClassify

/-! # Reverse comparison from coordinate consistency alone -/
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

variable [IsProbabilityMeasure μ] {P : Process μ ℱ B}

def report (W : (n : ℕ) → ℝ → Measure (RangeData × Y n)) (n : ℕ) (d : ℝ) :=
  (W n d).map Prod.snd

instance report_prob (n : ℕ) (d : ℝ) : IsProbabilityMeasure (report W n d) :=
  Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

theorem joint.simulate (hw : joint P W) (hr : reads W) (he : 0 < ε) :
    ∀ᶠ n in atTop, feasible (report W n) P.curveLaw (4*ε) := by
  filter_upwards [hw.predict hr he] with n hn
  obtain ⟨g,hg,hc⟩ := hn
  refine ⟨by positivity,draw P hg,inferInstance,fun d hd E hE => ?_⟩
  have hu (S : Set RangeData) (hs : MeasurableSet S) :
      (draw P hg ∘ₘ report W n d).real S ≤ (P.curveLaw d).real S + 4*ε :=
    draw_upper P he hd hg (hw n d hd) (hc d hd) hs
  have hc' := hu _ hE.compl
  rw [probReal_compl_eq_one_sub hE,probReal_compl_eq_one_sub hE] at hc'
  exact abs_le.mpr ⟨by linarith,by linarith [hu _ hE]⟩

theorem joint.reverse (hw : joint P W) (hr : reads W) :
    Tendsto (fun n => deficiency (report W n) P.curveLaw) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ hs => Eventually.of_forall fun n =>
    lt_of_lt_of_le hs (bounds (report W n) P.curveLaw).1,?_⟩
  intro e he
  filter_upwards [hw.simulate hr (show 0 < e/8 by positivity)] with n hn
  exact lt_of_le_of_lt (Resolution.upper hn) (by linarith)

assert_kernel_only joint.simulate
assert_kernel_only joint.reverse
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
