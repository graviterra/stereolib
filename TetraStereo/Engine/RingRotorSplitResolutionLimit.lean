import TetraStereo.Engine.RingRotorSplitResolutionSeparate

/-! # Any uniformly accurate scalar experiment separates from the curve -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Resolution

open Wiener
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} [IsProbabilityMeasure μ]

/-- No joint measurability of the target family in the drift is required. -/
theorem dichotomy (P : Process μ ℱ B) (V : ℕ → ℝ → Measure ℝ)
    [∀ n δ, IsProbabilityMeasure (V n δ)] {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∃ f, Accurate (V n) f (b n)) :
    Tendsto (fun n => deficiency P.curveLaw (V n)) atTop (𝓝 1) ∧
    Tendsto (fun n => deficiency (V n) P.curveLaw) atTop (𝓝 0) := by
  constructor
  · refine tendsto_order.mpr ⟨?_,fun _ hs => Eventually.of_forall fun n =>
      lt_of_le_of_lt (bounds P.curveLaw (V n)).2 hs⟩
    intro s hs
    have hz : Tendsto (fun k : ℕ => (2:ℝ)/k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
      (hz.eventually (gt_mem_nhds (sub_pos.mpr hs)))).exists
    have ht : Tendsto (fun n => 1 - b n/(1/(2*(k:ℝ)))^2 - (2:ℝ)/k) atTop (𝓝 (1 - (2:ℝ)/k)) := by
      simpa using ((hb.div_const ((1/(2*(k:ℝ)))^2)).const_sub 1).sub_const ((2:ℝ)/k)
    have hh : s < 1 - (2:ℝ)/k := by linarith
    filter_upwards [h,ht.eventually (lt_mem_nhds hh)] with n hn h'
    obtain ⟨f,hf⟩ := hn
    exact h'.trans_le (hf.separate P k hk)
  · refine tendsto_order.mpr ⟨fun _ hs => Eventually.of_forall fun n =>
      lt_of_lt_of_le hs (bounds (V n) P.curveLaw).1,?_⟩
    intro s hs
    obtain ⟨a,ha,ha'⟩ := exists_between hs
    filter_upwards [h,hb.eventually (gt_mem_nhds (sq_pos_of_pos ha))] with n hn h'
    obtain ⟨f,hf⟩ := hn
    exact (hf.simulate P ha h'.le).trans_lt ha'

assert_kernel_only dichotomy
end TetraStereo.Engine.RingSaddle.Resolution
