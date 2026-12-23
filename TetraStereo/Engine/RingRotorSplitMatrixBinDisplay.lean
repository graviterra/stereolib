import TetraStereo.Engine.RingRotorSplitMatrixBinZero

/-! # Joint Borel dependence of shapes, retention and first-zero offsets -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral Profile.Block TopologicalSpace
open Launch (Bath)
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
local instance displayMatrixJointMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance displayMatrixJointBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem translated_joint {g : Ω → C(ℝ,ℝ)} {u : Ω → ℝ}
    (hg : Measurable g) (hu : Measurable u) :
    Measurable fun ω => translated (g ω) (u ω) := by
  apply sample_embedding.measurable_comp_iff.mp
  refine measurable_pi_lambda _ fun j => ?_
  exact continuous_eval.measurable.comp (hg.prodMk (hu.add_const (denseSeq ℝ j)))

theorem displayed_joint {a : Ω → Fin (k+1) → ℝ} {x : Ω → ℝ} {R : Ω → Fin k → ℝ}
    {g : Ω → C(ℝ,ℝ)} (ha : Measurable a) (hx : Measurable x) (hR : Measurable R)
    (hg : Measurable g) :
    Measurable fun ω => displayed (a ω) (x ω) (R ω) (g ω) := by
  refine measurable_pi_lambda _ fun i => Measurable.prodMk ?_ ?_
  · exact translated_joint hg ((measurable_pi_apply i).comp hR)
  have hl : Measurable (fun ω => leftProbes (a ω) (x ω) i) :=
    ((measurable_pi_apply i.castSucc).comp ha).mul hx
  have hr : Measurable (fun ω => rightProbes (a ω) (x ω) i) :=
    ((measurable_pi_apply i.succ).comp ha).mul hx
  have hm : MeasurableSet {ω | g ω (leftProbes (a ω) (x ω) i) *
      g ω (rightProbes (a ω) (x ω) i) < 0} :=
    measurableSet_lt ((continuous_eval.measurable.comp (hg.prodMk hl)).mul
      (continuous_eval.measurable.comp (hg.prodMk hr))) measurable_const
  exact Measurable.ite hm (measurable_const.prodMk
    ((firstZero_joint hl hr hg).sub ((measurable_pi_apply i).comp hR))) measurable_const

assert_kernel_only displayed_joint
end TetraStereo.Engine.RingSaddle.Vary.Anchor
