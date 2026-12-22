import TetraStereo.Engine.RingRotorSplitBoostOrbit

/-! # Projecting the first split step along the common boost -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Missing Missing.OU Split Launch.FiniteShift

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (C : Cluster I J)
namespace Cluster

open Sampled

/-- The kicks are in mass-weighted velocity coordinates. -/
def balanced (F : I × J → ℝ) :=
  ∀ j, (∑ i, Real.sqrt (C.m i) * F (i,j)) = 0

theorem score_zero {F : I × J → ℝ} (h : C.balanced F) : score C.axis F = 0 := by
  rw [← C.projection]
  unfold balanced at h
  simp [read,com,h]

structure Midpoint (C : Cluster I J) (S : Schedule (I × J)) (t : ℝ) : Prop where
  time : 0 < t
  regular : S.Regular
  left : S.a 0 = t/2
  right : S.b 0 = t/2
  decay : ∀ p, S.decay p 0 = Real.exp (-t)
  thermostat : ∀ p, S.noise p 0 = noiseV t

variable {C} {S : Schedule (I × J)} {t : ℝ} (H : C.Midpoint S t)
include H

lemma first (x : Phase (I × J)) (w : I × J → ℝ) :
    C.read (C.com (S.step 0 x w).1) = score C.axis x.1 +
      t/2*noiseV t*(midGain t*score C.axis (S.speed 0 x) + score C.axis w) := by
  rw [C.projection]
  have hσ : 0 < noiseV t := Real.sqrt_pos.mpr (velocity_variance_pos H.time)
  simp only [score,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Schedule.step,H.left,H.right,H.decay,H.thermostat,midGain]
  field_simp
  ring

assert_kernel_only score_zero
assert_kernel_only first

end Cluster

end TetraStereo.Engine.RingSaddle.Boost
