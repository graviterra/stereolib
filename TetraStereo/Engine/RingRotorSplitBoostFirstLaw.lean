import TetraStereo.Engine.RingRotorSplitBoostFirst
import TetraStereo.Engine.RingRotorSplitStorageRow

/-! # The observed molecular center of mass generates the free scalar experiment -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Missing Missing.OU Split Launch.FiniteShift

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (C : Cluster I J)
namespace Cluster

open Sampled GaussianBound

def firstLaw (S : Schedule (I × J)) (x : Phase (I × J)) (d : ℝ) :=
  (S.law (C.boost x d)).map (fun r => C.com (r 0))

variable {C} {S : Schedule (I × J)} {t : ℝ}

theorem projected (H : C.Midpoint S t) (x : Phase (I × J)) (d : ℝ) :
    (C.firstLaw S x d).map C.read =
      single (score C.axis x.1) t (score C.axis (S.speed 0 x) + Real.sqrt C.M*d) := by
  have hm : Measurable (fun r : ℕ → I × J → ℝ => C.com (r 0)) :=
    C.measurable_com.comp (measurable_pi_apply _)
  have hw : (white ((I × J) × ℕ)).map (fun w => Storage.unpack w 0) = standard (I × J) := by
    rw [Storage.white_row,white,Measure.infinitePi_eq_pi]
  have hσ : (standard (I × J)).map (score C.axis) = Launch.normal := by
    rw [score_law,C.unit_axis,Real.toNNReal_one]
  rw [firstLaw,Schedule.law,Measure.map_map hm (S.measurable_positions _ H.regular),
    Measure.map_map C.measurable_read (hm.comp (S.measurable_positions _ H.regular)),
    single,← channel_shift,← hσ,← hw,
    Measure.map_map (measurable_score _) (by unfold Storage.unpack; fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by unfold Storage.unpack; fun_prop)]
  congr 1
  funext w
  have he := first H (C.boost x d) (Storage.unpack w 0)
  have hz : S.speed 0 (C.boost x d) = C.shift (S.speed 0 x) (Real.sqrt C.M*d) := by
    funext p
    simp only [Schedule.speed,boost,shift]
    ring
  rw [hz,C.score_shift] at he
  exact he

assert_kernel_only projected

end Cluster

end TetraStereo.Engine.RingSaddle.Boost
