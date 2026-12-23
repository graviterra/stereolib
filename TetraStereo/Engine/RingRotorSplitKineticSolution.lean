import TetraStereo.Engine.RingRotorSplitKineticFisher

/-! # Fixed-grid information for any version of the continuous free diffusion -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Kinetic
open Wiener Sampled Missing Missing.OU Launch Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t : ℝ}

def readings (X : ℝ → Ω → ℝ → Initial) (t v : ℝ) (ω : Ω) (j : ℕ) :=
  (X v ω (((j:ℝ)+1)*t)).1

variable {q : ℝ} {X : ℝ → Ω → ℝ → Initial}

omit [IsProbabilityMeasure μ] in
theorem readings_eq (H : Wiener.Process μ ℱ B) (ht : 0 < t)
    (hX : ∀ v, ∀ᵐ ω ∂μ, Solution (q,v) (fun s => B s ω) (X v ω)) (v : ℝ) :
    readings X t v =ᵐ[μ] sample B (q,v) t := by
  filter_upwards [hX v] with ω hw
  funext j
  simp only [readings,sample,state,Nat.cast_add,Nat.cast_one,endpoint]
  rw [hw.unique (H.continuous ω) (by positivity)]

theorem solution_model (H : Wiener.Process μ ℱ B) (ht : 0 < t)
    (hX : ∀ v, ∀ᵐ ω ∂μ, Solution (q,v) (fun s => B s ω) (X v ω)) :
    GaussianExperiment (fun v => μ.map (readings X t v)) (physicalScore ht q)
      (√(t/(t-2*shear t))-1) := by
  have he : (fun v => μ.map (readings X t v)) = observation μ B q t :=
    funext fun v => Measure.map_congr (readings_eq H ht hX v)
  rw [he]
  exact infinite_model H ht q

theorem solution_information (H : Wiener.Process μ ℱ B) (ht : 0 < t)
    (hX : ∀ v, ∀ᵐ ω ∂μ, Solution (q,v) (fun s => B s ω) (X v ω)) (v : ℝ) :
    information (fun d => μ.map (readings X t d)) (physicalScore ht q)
      (ceilingRoot t-1) v = √(t/(t-2*shear t))-1 :=
  (solution_model H ht hX).fisher v

assert_kernel_only solution_model
assert_kernel_only solution_information
end TetraStereo.Engine.RingSaddle.Kinetic
