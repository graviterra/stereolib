import TetraStereo.Engine.RingRotorSplitDonskerPort
import TetraStereo.Engine.RingRotorSplitBiasNewWDilate
import TetraStereo.Engine.RingRotorSplitMatrixHalfZoom
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Measurable continuous paths on the whole real line, held at zero before launch -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

local instance dLineM0 : MeasurableSpace C(Interval,ℝ) := borel _
local instance dLineB0 : BorelSpace C(Interval,ℝ) := ⟨rfl⟩
local instance dLineM1 : MeasurableSpace C(ℝ,ℝ) := borel _
local instance dLineB1 : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'}
    {ℱ : Filtration ℝ mΩ'} {B : ℝ → Ω' → ℝ}

def halfPath (P : Wiener.Process ν ℱ B) (ω : Ω') : C(ℝ,ℝ) :=
  ⟨fun t => B (max t 0) ω, (P.continuous ω).comp (continuous_id.max continuous_const)⟩

lemma halfPath_meas (P : Wiener.Process ν ℱ B) : Measurable (halfPath P) := by
  let sample (f : C(ℝ,ℝ)) (q : ℚ) := f q
  have he : MeasurableEmbedding sample := by
    have hm : Measurable sample := measurable_pi_lambda _ fun q =>
      (continuous_eval_const (q:ℝ)).measurable
    apply hm.measurableEmbedding
    intro f g hfg
    apply DFunLike.coe_injective
    apply Continuous.ext_on Rat.denseRange_cast f.continuous g.continuous
    rintro _ ⟨q,rfl⟩
    exact congrFun hfg q
  exact he.measurable_comp_iff.mp <| measurable_pi_lambda _ fun q =>
    P.meas (le_max_right (q:ℝ) 0)

lemma halfPath_at (P : Wiener.Process ν ℱ B) (ω : Ω') (t : ℝ) (ht : 0 ≤ t) :
    halfPath P ω t = B t ω := by
  change B (max t 0) ω = _
  rw [max_eq_left ht]

lemma halfPath_flat (P : Wiener.Process ν ℱ B) (ω : Ω') :
    FlatStart (halfPath P ω) := by
  intro t
  change B (max t 0) ω = B (max (max t 0) 0) ω
  rw [max_eq_left (le_max_right _ _)]

omit [MeasurableSpace Ω] in
lemma halfWalk_flat (X : ℕ → Ω → ℝ) (v L : ℝ) (ω : Ω) :
    FlatStart (halfWalk X v L ω) := by
  intro t
  simp only [halfWalk,drawSpline,ContinuousMap.coe_mk,max_eq_left (le_max_right t (0:ℝ))]

assert_kernel_only halfPath_meas
assert_kernel_only halfWalk_flat
end TetraStereo.Engine.RingSaddle.Width
