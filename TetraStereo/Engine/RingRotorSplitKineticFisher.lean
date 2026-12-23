import TetraStereo.Engine.RingRotorSplitTestingLimit
import TetraStereo.Engine.RingRotorSplitKineticPhysical

/-! # Exact Fisher information, mutual absolute continuity, and nonzero testing risk -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Kinetic
open Wiener Sampled Missing Missing.OU Launch Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t : ℝ}

def information (P : ℝ → Measure Record) (S : Record → ℝ) (j v : ℝ) :=
  ∫ y, (deriv (fun b => Real.log (tilt b j (S y)).toReal) v)^2 ∂P v

theorem finite_fisher (H : Wiener.Process μ ℱ B) (ht : 0 < t) (q v : ℝ) (n : ℕ) :
    information (fun d => (observation μ B q t d).map (cut n))
      (fun y => (noiseV t)⁻¹ * (machine ht).statistic (segment (grid t) 0 n) q y)
      (velocityInfo t n) v = velocityInfo t n :=
  (finite_model H ht q n).fisher v

theorem infinite_fisher (H : Wiener.Process μ ℱ B) (ht : 0 < t) (q v : ℝ) :
    information (observation μ B q t) (physicalScore ht q) (ceilingRoot t - 1) v =
      √(t / (t - 2 * shear t)) - 1 :=
  (infinite_model H ht q).fisher v

theorem fisher_limit (H : Wiener.Process μ ℱ B) (ht : 0 < t) (q v : ℝ) :
    Tendsto (fun n => information (fun d => (observation μ B q t d).map (cut n))
      (fun y => (noiseV t)⁻¹ * (machine ht).statistic (segment (grid t) 0 n) q y)
      (velocityInfo t n) v) atTop
      (𝓝 (information (observation μ B q t) (physicalScore ht q) (ceilingRoot t-1) v)) := by
  simp_rw [finite_fisher H ht,infinite_fisher H ht]
  exact velocityInfo_limit ht

theorem equivalent (H : Wiener.Process μ ℱ B) (ht : 0 < t) (q u v : ℝ) :
    observation μ B q t u ≪ observation μ B q t v := by
  rw [(infinite_model H ht q).relative u v]
  exact withDensity_absolutelyContinuous _ _

theorem testing (H : Wiener.Process μ ℱ B) (ht : 0 < t) (q u v : ℝ) :
    let risk := normalCDF (-|v-u| * √(√(t/(t-2*shear t))-1)/2)
    0 < risk ∧ OptimalError (observation μ B q t u) (observation μ B q t v) risk :=
  ⟨normalCDF_pos _, (infinite_model H ht q).testing u v⟩

assert_kernel_only fisher_limit
assert_kernel_only infinite_fisher
assert_kernel_only equivalent
assert_kernel_only testing
end TetraStereo.Engine.RingSaddle.Kinetic
