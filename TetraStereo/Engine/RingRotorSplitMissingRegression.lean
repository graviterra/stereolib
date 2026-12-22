import TetraStereo.Engine.RingRotorSplitMissingFlow
import TetraStereo.Engine.RingRotorSplitMissingIntegral

/-!
# The free velocity and the regression residual

Every linear combination is one deterministic Wiener integral. Its
variance splits orthogonally at the exact shear coefficient.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing

open Wiener Filter Topology Real Set
namespace OU
open Sampled

def weight (y b t s : ℝ) := y * exp (s-t) + b
def rate (y t s : ℝ) := y * exp (s-t)

theorem weight_deriv (y b t s : ℝ) : HasDerivAt (weight y b t) (rate y t s) s := by
  convert ((((hasDerivAt_id' s).sub_const t).exp.const_mul y).add_const b) using 1
  simp [rate]

theorem weight_integral (y b t : ℝ) :
    (∫ s in (0:ℝ)..t, weight y b t s ^ 2) =
      y^2 * ((1-exp (-t)^2)/2) + 2*y*b*(1-exp (-t)) + b^2*t := by
  let F := fun s => y^2/2 * exp (s-t)^2 + 2*y*b * exp (s-t) + b^2*s
  have hd (s : ℝ) : HasDerivAt F (weight y b t s ^ 2) s := by
    have he := ((hasDerivAt_id' s).sub_const t).exp
    convert ((((he.pow 2).const_mul (y^2/2)).add (he.const_mul (2*y*b))).add
      ((hasDerivAt_id' s).const_mul (b^2))) using 1
    simp only [weight]
    ring
  have hc : Continuous (fun s => weight y b t s ^ 2) := by unfold weight; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  simp only [F, sub_self, zero_sub, exp_zero]
  ring

theorem variance (a b t : ℝ) :
    (∫ s in (0:ℝ)..t, weight (a-b*(1+shear t)) b t s ^ 2) =
      a^2 * ((1-exp (-t)^2)/2) + b^2 * (t-2*shear t) := by
  rw [weight_integral,shear]
  have hp : 0 < 1 + exp (-t) := by positivity
  field_simp
  ring

def pairNoise (w : ℝ → ℝ) (t : ℝ) :=
  (w t - memory w t, memory w t - shear t * (w t - memory w t))

theorem project (w : ℝ → ℝ) (a b t : ℝ) :
    a * (pairNoise w t).1 + b * (pairNoise w t).2 =
      integrate (weight (a-b*(1+shear t)) b t) (rate (a-b*(1+shear t)) t) w t := by
  have he (y : ℝ) : (∫ s in (0:ℝ)..t, rate y t s * w s) = y * memory w t := by
    have h : (fun s => rate y t s * w s) =
        fun s => (y * exp (-t)) * (exp s * w s) := by
      funext s
      rw [rate,sub_eq_add_neg,exp_add]
      ring
    rw [h, intervalIntegral.integral_const_mul,memory,mul_assoc]
  rw [integrate, he]
  simp only [weight,sub_self,exp_zero,pairNoise]
  ring

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
    {B : ℝ → Ω → ℝ} {t : ℝ}

theorem projection_known (H : Process μ ℱ B) (ht : 0 ≤ t) (a b : ℝ) :
    Measurable[ℱ t] (fun ω => a * (pairNoise (fun s => B s ω) t).1 +
      b * (pairNoise (fun s => B s ω) t).2) := by
  simp_rw [project]
  exact integral_known H ht (weight_deriv (a-b*(1+shear t)) b t) (by unfold rate; fun_prop)

theorem pair_known (H : Process μ ℱ B) (ht : 0 ≤ t) :
    Measurable[ℱ t] (fun ω => pairNoise (fun s => B s ω) t) := by
  have h₁ := projection_known H ht 1 0
  have h₂ := projection_known H ht 0 1
  simp only [one_mul, zero_mul, zero_add, add_zero] at h₁ h₂
  exact h₁.prodMk h₂

variable [IsProbabilityMeasure μ]

theorem projection_law (H : Process μ ℱ B) (ht : 0 ≤ t) (a b : ℝ) :
    μ.map (fun ω => a * (pairNoise (fun s => B s ω) t).1 +
      b * (pairNoise (fun s => B s ω) t).2) =
    gaussianReal 0 (a^2 * ((1-exp (-t)^2)/2) + b^2 * (t-2*shear t)).toNNReal := by
  simp_rw [project]
  rw [integral_law H ht (weight_deriv (a-b*(1+shear t)) b t) (by unfold rate; fun_prop), variance]

theorem pair_law (H : Process μ ℱ B) (ht : 0 < t) :
    μ.map (fun ω => pairNoise (fun s => B s ω) t) =
      (gaussianReal 0 ((1-exp (-t)^2)/2).toNNReal).prod
        (gaussianReal 0 (t-2*shear t).toNNReal) := by
  apply Measure.ext_of_charFunDual
  funext L
  let a := L (1,0)
  let b := L (0,1)
  have he : (L : Initial → ℝ) = fun p => a*p.1 + b*p.2 := by
    funext p
    have hp : p = p.1 • ((1,0) : Initial) + p.2 • ((0,1) : Initial) := by
      ext <;> simp
    conv_lhs => rw [hp, map_add, map_smul, map_smul]
    simp only [smul_eq_mul,a,b]
    ring
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,he,
    Measure.map_map (by fun_prop) ((pair_known H ht.le).mono (ℱ.le _) le_rfl)]
  congr 1
  exact (projection_law H ht.le a b).trans
    (Launch.gaussian_combine measurable_id measurable_id
      (velocity_variance_pos ht).le (bridge_variance_pos ht).le
      Measure.map_id Measure.map_id a b).symm

assert_kernel_only pair_known
assert_kernel_only pair_law
end OU
end TetraStereo.Engine.RingSaddle.Missing
