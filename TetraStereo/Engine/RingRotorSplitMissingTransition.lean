import TetraStereo.Engine.RingRotorSplitMissingPhysical
import TetraStereo.Engine.RingRotorSplitMissingRegression

/-! # Exact transition from the integrated free Langevin equation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing

open Wiener Filter Topology Real Set
namespace OU
open Sampled
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
    {B : ℝ → Ω → ℝ} {t : ℝ}

def recoverState (x : Initial) (t : ℝ) (p : ℝ × ℝ) : Initial :=
  (x.1 + shear t * x.2 + p.2 + shear t * (exp (-t)*x.2 + p.1), exp (-t)*x.2 + p.1)

@[fun_prop] theorem recoverState_meas (x : Initial) (t : ℝ) : Measurable (recoverState x t) := by
  unfold recoverState
  fun_prop

theorem recoverState_eq (x : Initial) (w : ℝ → ℝ) (t : ℝ) :
    recoverState x t (pairNoise w t) = flow x w t := by
  apply Prod.ext
  · simp only [recoverState,pairNoise,flow,shear]
    have hp : 0 < 1+exp (-t) := by positivity
    field_simp
    ring
  · simp only [recoverState,pairNoise,flow]
    ring

def endpoint (B : ℝ → Ω → ℝ) (x : Initial) (t : ℝ) (ω : Ω) :=
  flow x (fun s => B s ω) t

theorem endpoint_known (H : Process μ ℱ B) (ht : 0 ≤ t) (x : Initial) :
    Measurable[ℱ t] (endpoint B x t) := by
  have e : endpoint B x t = recoverState x t ∘
      (fun ω => pairNoise (fun s => B s ω) t) := funext fun _ => (recoverState_eq ..).symm
  rw [e]
  exact (recoverState_meas x t).comp (pair_known H ht)

variable [IsProbabilityMeasure μ]

theorem transition (H : Process μ ℱ B) (ht : 0 < t) (x : Initial) :
    μ.map (endpoint B x t) = kinetic t x := by
  have e : endpoint B x t = recoverState x t ∘
      (fun ω => pairNoise (fun s => B s ω) t) := funext fun _ => (recoverState_eq ..).symm
  rw [e, ← Measure.map_map (recoverState_meas ..) ((pair_known H ht.le).mono (ℱ.le _) le_rfl),
    pair_law H ht, kinetic_apply]
  let a := x.1 + shear t * x.2
  let b := exp (-t) * x.2
  let U := gaussianReal 0 ((1-exp (-t)^2)/2).toNNReal
  let V := gaussianReal 0 (t-2*shear t).toNNReal
  have h := Measure.map_prod_map V U (measurable_id'.const_add a) (measurable_id'.const_add b)
  unfold U V at h
  rw [gaussianReal_map_const_add,gaussianReal_map_const_add,zero_add,zero_add] at h
  rw [h, ← Measure.prod_swap (μ := U) (ν := V),
    Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem phase_law (H : Process μ ℱ B) (ht : 0 < t) (x : Initial) :
    μ.map (Prod.swap ∘ endpoint B x t) = phase t x := by
  rw [← Measure.map_map measurable_swap ((endpoint_known H ht.le x).mono (ℱ.le _) le_rfl),
    transition H ht,← phase_kinetic ht,Measure.map_map measurable_swap measurable_swap]
  exact Measure.map_id

theorem solution_law (H : Process μ ℱ B) (ht : 0 < t) (x : Initial)
    (X : Ω → ℝ → Initial) (hs : ∀ ω, Solution x (fun r => B r ω) (X ω)) :
    μ.map (fun ω => X ω t) = kinetic t x := by
  have he : (fun ω => X ω t) = endpoint B x t :=
    funext fun ω => (hs ω).unique (H.continuous ω) ht.le
  rw [he,transition H ht]

assert_kernel_only endpoint_known
assert_kernel_only transition
assert_kernel_only phase_law
assert_kernel_only solution_law
end OU
end TetraStereo.Engine.RingSaddle.Missing
