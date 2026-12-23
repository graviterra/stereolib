import TetraStereo.Engine.RingRotorSplitDonskerAssemble
import TetraStereo.Engine.RingRotorSplitBiasNewWLimit
import TetraStereo.Engine.RingRotorSplitKineticGrid

/-! # Brownian paths and their rescaled increments on a regular mesh -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

local instance dBrownianM : MeasurableSpace C(Interval,ℝ) := borel _
local instance dBrownianB : BorelSpace C(Interval,ℝ) := ⟨rfl⟩

variable {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {ν : Measure Ω'}
    {ℱ : Filtration ℝ mΩ'} {B : ℝ → Ω' → ℝ}

def unitPath (H : Wiener.Process ν ℱ B) (ω : Ω') : C(Interval,ℝ) :=
  ⟨fun t => B t.val ω,(H.continuous ω).comp continuous_subtype_val⟩

def meshPath (H : Wiener.Process ν ℱ B) (m : ℕ) (ω : Ω') :=
  polygon m (nodal m (unitPath H ω))

lemma meshPath_meas (H : Wiener.Process ν ℱ B) (m : ℕ) : Measurable (meshPath H m) :=
  (continuous_polygon m).measurable.comp
    (measurable_pi_lambda _ fun j => H.meas (samplePoint m j).2.1)

lemma unitPath_meas (H : Wiener.Process ν ℱ B) : Measurable (unitPath H) :=
  measurable_of_tendsto_metrizable (meshPath_meas H)
    (tendsto_pi_nhds.mpr fun ω => polygon_converges (unitPath H ω))

def increments (B : ℝ → Ω' → ℝ) (m : ℕ) (ω : Ω') (i : Fin m) :=
  √(m:ℝ) * (B (((i:ℕ)+1:ℝ)/m) ω - B ((i:ℝ)/m) ω)

lemma increments_meas (H : Wiener.Process ν ℱ B) (m : ℕ) :
    Measurable (increments B m) := by
  refine measurable_pi_lambda _ fun i => ?_
  exact ((H.meas (show 0 ≤ ((i:ℝ)+1)/m by positivity)).sub
    (H.meas (show 0 ≤ (i:ℝ)/m by positivity))).const_mul _

theorem mesh_eq (H : Wiener.Process ν ℱ B) {m : ℕ} (hm : 0 < m) (ω : Ω') :
    meshPath H m ω = polygon m (assemble m (√(m:ℝ))⁻¹ (increments B m ω)) := by
  refine polygon_agree hm _ _ fun j hj => ?_
  rw [assemble_sum hj _ _ (fun i => √(m:ℝ) * B ((i:ℝ)/m) ω)
    (by intro i; simp only [increments,Nat.cast_add,Nat.cast_one,mul_sub])]
  change B (samplePoint m j).val ω = _
  rw [samplePoint_eq hm hj,Nat.cast_zero,zero_div,H.start,mul_zero,sub_zero]
  field_simp

assert_kernel_only unitPath_meas
assert_kernel_only mesh_eq
end TetraStereo.Engine.RingSaddle.Width
