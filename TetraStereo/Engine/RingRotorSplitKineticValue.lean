import TetraStereo.Engine.RingRotorSplitKineticLaw
import TetraStereo.Engine.RingRotorSampledPrecision

/-! # Equality of likelihood precision and physical velocity-shift cost -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Kinetic
open Wiener Sampled Missing Missing.OU Launch Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t : ℝ}

theorem extra_cost (ht : 0 < t) (y : ℝ) :
    (y + 1)^2 / extra t =
      (shear t * (noiseV t + noiseV t*y))^2 / (t-2*shear t) := by
  have hx := (hv ht).ne'
  have hy := (hq ht).ne'
  have hz := (hc ht).ne'
  have hh : noiseQ t ^2 = t-2*shear t := sq_sqrt (bridge_variance_pos ht).le
  rw [← hh,extra]
  field_simp
  ring

theorem step_agrees (ht : 0 < t) (j y : ℝ) :
    cost (exp (-t)) (extra t) 1 (j*noiseV t^2) 1 y =
      stepCost t (noiseV t) (noiseV t*y) + j*(noiseV t*y)^2 := by
  have hx := (hv ht).ne'
  have hs : noiseV t ^ 2 = (1-exp (-t)^2)/2 := sq_sqrt (velocity_variance_pos ht).le
  rw [cost,stepCost,← hs,mul_one,mul_one,extra_cost ht]
  have he : (noiseV t*y-exp (-t)*noiseV t)^2 / noiseV t^2 = (y-exp (-t))^2 := by
    field_simp
  rw [he]
  ring

theorem valid_grid (ht : 0 < t) (i : ℕ) : 0 ≤ (grid t i).2 := (extra_pos ht).le

theorem grid_precision (ht : 0 < t) (i n : ℕ) :
    precision (exp (-t)) (segment (grid t) i n) = velocityInfo t n * noiseV t^2 := by
  induction n generalizing i with
  | zero => rw [velocityInfo_zero,zero_mul]; rfl
  | succ n ih =>
    have hh := Bridge.precision_nonneg (a := exp (-t))
      (segment_valid (valid_grid ht) (i+1) n)
    rw [ih] at hh
    have he := step_minimum (exp (-t)) 1 1 (extra_pos ht) hh
    have hR : Set.range (cost (exp (-t)) (extra t) 1 (velocityInfo t n * noiseV t ^ 2) 1) =
        Set.range (fun y => stepCost t (noiseV t) y + velocityInfo t n*y^2) := by
      ext u
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨noiseV t*y,(step_agrees ht _ _).symm⟩
      rintro ⟨y,rfl⟩
      exact ⟨y/noiseV t,by rw [step_agrees ht,mul_div_cancel₀ _ (hv ht).ne']⟩
    rw [hR,one_pow,mul_one] at he
    rw [Launch.segment,show grid t i = (1,extra t) from rfl,precision]
    rw [ih]
    exact he.unique (velocityInfo_minimum ht n (noiseV t))

theorem grid_limit (ht : 0 < t) :
    Tendsto (fun n => precision (exp (-t)) (segment (grid t) 0 n)) atTop
      (𝓝 ((ceilingRoot t - 1)*noiseV t^2)) := by
  simp_rw [grid_precision ht]
  exact (velocityInfo_limit ht).mul_const _

assert_kernel_only grid_precision
assert_kernel_only grid_limit
end TetraStereo.Engine.RingSaddle.Kinetic
