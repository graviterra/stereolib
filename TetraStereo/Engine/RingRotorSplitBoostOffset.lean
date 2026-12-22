import TetraStereo.Engine.RingRotorSplitBoostForce

/-! # Subtracting a known kick removes any need for force cancellation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Missing Missing.OU Split Launch.FiniteShift

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (C : Cluster I J)
namespace Cluster

open Sampled

def offset (S : Schedule (I × J)) (t : ℝ) (x : Phase (I × J)) (y : J → ℝ) :=
  C.read y - (score C.axis x.1 + t/2*(1+Real.exp (-t))*score C.axis (S.speed 0 x))

omit [Nonempty I] in
@[fun_prop] theorem measurable_offset (S : Schedule (I × J)) (t : ℝ) (x : Phase (I × J)) :
    Measurable (C.offset S t x) := C.measurable_read.sub_const _

theorem adjusted {S : Schedule (I × J)} {t : ℝ} (H : C.Midpoint S t) (x : Phase (I × J))
    (d : ℝ) : (C.firstLaw S x d).map (C.offset S t x) = single 0 t (0+Real.sqrt C.M*d) := by
  let f := fun y : ℝ =>
    y - (score C.axis x.1 + t/2*(1+Real.exp (-t))*score C.axis (S.speed 0 x))
  have hf : Measurable f := by unfold f; fun_prop
  change (C.firstLaw S x d).map (f ∘ C.read) = _
  rw [← Measure.map_map hf C.measurable_read,projected H,single,single,← channel_shift,
    ← channel_shift,Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  have hσ : 0 < noiseV t := Real.sqrt_pos.mpr (velocity_variance_pos H.time)
  simp only [Function.comp_apply,f,midGain]
  field_simp
  ring

assert_kernel_only adjusted

end Cluster

end TetraStereo.Engine.RingSaddle.Boost
