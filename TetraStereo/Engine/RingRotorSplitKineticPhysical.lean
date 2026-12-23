import TetraStereo.Engine.RingRotorSplitKineticValue

/-! # Physical velocity as the parameter of the finite and infinite Gaussian experiments -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Kinetic
open Wiener Sampled Missing Missing.OU Launch Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t : ℝ}

theorem rescale {A : Type} [MeasurableSpace A] {P : ℝ → Measure A} {S : A → ℝ}
    {J σ : ℝ} (hσ : 0 < σ) (h : GaussianExperiment P S (J*σ^2)) :
    GaussianExperiment (fun v => P (σ⁻¹*v)) (fun y => σ⁻¹ * S y) J := by
  have hj : 0 ≤ J := nonneg_of_mul_nonneg_left h.nonneg (by positivity)
  refine ⟨hj,h.meas.const_mul _,?_,?_⟩
  · intro v
    rw [mul_zero,h.density]
    congr 1
    funext y
    unfold tilt
    congr 2
    field_simp
  intro v
  change (P (σ⁻¹*v)).map ((σ⁻¹ * ·) ∘ S) = _
  rw [← Measure.map_map (by fun_prop) h.meas,h.statistic,gaussianReal_map_const_mul]
  congr 1
  · field_simp
  · apply NNReal.eq
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hj]
    change (σ⁻¹)^2 * _ = _
    field_simp

theorem finite_model (H : Wiener.Process μ ℱ B) (ht : 0 < t) (q : ℝ) (n : ℕ) :
    GaussianExperiment (fun v => (observation μ B q t v).map (cut n))
      (fun y => (noiseV t)⁻¹ * (machine ht).statistic (segment (grid t) 0 n) q y)
      (velocityInfo t n) := by
  have h := (machine ht).forced (segment_valid (valid_grid ht) 0 n) q
  rw [show (machine ht).a = exp (-t) from rfl,grid_precision ht] at h
  simp_rw [observation_eq H ht,Scheme.marginal]
  exact rescale (hv ht) h

def physicalScore (ht : 0 < t) (q : ℝ) (y : Record) := (noiseV t)⁻¹ *
  Launch.terminal ((machine ht).full (grid t) q) ((ceilingRoot t - 1)*noiseV t^2) y

theorem infinite_model (H : Wiener.Process μ ℱ B) (ht : 0 < t) (q : ℝ) :
    GaussianExperiment (observation μ B q t) (physicalScore ht q) (ceilingRoot t - 1) := by
  have h := (machine ht).infinite (grid t) q (valid_grid ht) (extra_pos ht) (grid_limit ht)
  rw [show observation μ B q t = _ from funext (observation_eq H ht q)]
  exact rescale (hv ht) h

assert_kernel_only finite_model
assert_kernel_only infinite_model
end TetraStereo.Engine.RingSaddle.Kinetic
