import TetraStereo.Engine.RingRotorSplitMissingModel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pathwise existence and uniqueness for the free kinetic Langevin equation

Additive noise permits an ordinary integral equation for every continuous
driving path. The velocity itself need not be differentiable.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing
open Launch Sampled Split GaussianBound

open Real Set
namespace OU

def memory (w : ℝ → ℝ) (t : ℝ) := exp (-t) * ∫ s in (0:ℝ)..t, exp s * w s

def flow (x : Initial) (w : ℝ → ℝ) (t : ℝ) : Initial :=
  (x.1 + x.2*(1-exp (-t)) + memory w t, exp (-t)*x.2 + w t - memory w t)

structure Solution (x : Initial) (w : ℝ → ℝ) (X : ℝ → Initial) : Prop where
  cont : Continuous X
  position : ∀ t ≥ 0, (X t).1 = x.1 + ∫ s in (0:ℝ)..t, (X s).2
  velocity : ∀ t ≥ 0, (X t).2 = x.2 + w t - ∫ s in (0:ℝ)..t, (X s).2

variable {w : ℝ → ℝ} {X : ℝ → Initial} {x : Initial} {t : ℝ}

theorem memory_deriv (hw : Continuous w) (t : ℝ) :
    HasDerivAt (memory w) (w t - memory w t) t := by
  have hc : Continuous (fun s => exp s * w s) := by fun_prop
  have he := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert ((hasDerivAt_id' t).neg.exp.mul he) using 1
  unfold memory
  simp only [Pi.neg_apply,exp_neg]
  have hp := exp_pos t
  field_simp
  ring

theorem solution (x : Initial) (hw : Continuous w) : Solution x w (flow x w) := by
  have hm : Continuous (memory w) :=
    continuous_iff_continuousAt.mpr fun t => (memory_deriv hw t).continuousAt
  have ht : Continuous (flow x w) := by unfold flow; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun s => (flow x w s).1) (flow x w t).2 t := by
    convert (((((hasDerivAt_id' t).neg.exp.const_sub 1).const_mul x.2).const_add x.1).add
      (memory_deriv hw t)) using 1
    simp only [flow,Pi.neg_apply]
    ring
  have he (t : ℝ) : (∫ s in (0:ℝ)..t, (flow x w s).2) = (flow x w t).1 - x.1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (ht.snd.intervalIntegrable _ _)]
    simp [flow,memory]
  refine ⟨ht,fun t _ => ?_,fun t _ => ?_⟩
  · rw [he]; ring
  · rw [he]; simp only [flow]; ring

theorem Solution.unique (h : Solution x w X) (hw : Continuous w) (ht : 0 ≤ t) :
    X t = flow x w t := by
  let A := fun s => ∫ r in (0:ℝ)..s, (X r).2
  let G := fun s => exp s * (A s - x.2)
  have hc : Continuous (fun s => exp s * w s) := by fun_prop
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt G (exp s * w s) s := by
    rw [uIcc_of_le ht] at hs
    have ha : HasDerivAt A (X s).2 s := intervalIntegral.integral_hasDerivAt_right
      (h.cont.snd.intervalIntegrable _ _)
      h.cont.snd.aestronglyMeasurable.stronglyMeasurableAtFilter h.cont.snd.continuousAt
    convert (Real.hasDerivAt_exp s).mul (ha.sub_const x.2) using 1
    rw [h.velocity _ hs.1]
    unfold A
    ring
  have he : memory w t = A t - x.2*(1-exp (-t)) := by
    rw [memory,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    simp only [G,show A 0 = 0 by simp [A],exp_zero,exp_neg]
    have hp := exp_pos t
    field_simp
    ring
  apply Prod.ext
  · rw [h.position _ ht]
    simp only [flow,he,A]
    ring
  · rw [h.velocity _ ht]
    simp only [flow,he,A]
    ring

def futureNoise (w : ℝ → ℝ) (t r : ℝ) := w (t+r) - w t

theorem Solution.restart (h : Solution x w X) (ht : 0 ≤ t) :
    Solution (X t) (futureNoise w t) (fun r => X (t+r)) := by
  have he (r : ℝ) :
      (∫ s in (0:ℝ)..(t+r), (X s).2) =
        (∫ s in (0:ℝ)..t, (X s).2) + ∫ s in (0:ℝ)..r, (X (t+s)).2 := by
    rw [intervalIntegral.integral_comp_add_left (fun s => (X s).2),add_zero,
      intervalIntegral.integral_add_adjacent_intervals
        (h.cont.snd.intervalIntegrable _ _) (h.cont.snd.intervalIntegrable _ _)]
  refine ⟨h.cont.comp (continuous_const.add continuous_id),fun r hr => ?_,fun r hr => ?_⟩
  · rw [h.position _ (add_nonneg ht hr),h.position _ ht,he,add_assoc]
  · rw [h.velocity _ (add_nonneg ht hr),h.velocity _ ht,he,futureNoise]
    ring

theorem flow_restart (hw : Continuous w) (x : Initial) (ht : 0 ≤ t) {r : ℝ} (hr : 0 ≤ r) :
    flow x w (t+r) = flow (flow x w t) (futureNoise w t) r :=
  ((solution x hw).restart ht).unique (by unfold futureNoise; fun_prop) hr

assert_kernel_only solution
assert_kernel_only Solution.unique
assert_kernel_only flow_restart
end OU
end TetraStereo.Engine.RingSaddle.Missing
