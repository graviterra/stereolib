import TetraStereo.Engine.RingRotorSplitMatrixNoisyTrajectory

/-! # Physical likelihood, Fisher information and minimum testing error -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

open Bridge
namespace Coupled
variable {ι : Type} (M : Coupled ι)

variable [Fintype ι]

def statistic (xs : Schedule) (q u g : ι → ℝ) (y : ι → Record) :=
  weighted (score M.a xs) (precision M.a xs) u g (M.adjust xs 0 q (M.f 0 q) y)

theorem experiment_line {xs : Schedule} (h : valid xs) (q u g : ι → ℝ) :
    GaussianExperiment (fun d => M.positions xs q (direction u g d))
      (M.statistic xs q u g) (total (precision M.a xs) g) := by
  have he := parallel (experiment h M.a) u g
  simp_rw [M.position_law]
  exact he.transfer (M.transform xs 0 q (M.f 0 q)).measurable
    (he.meas.comp (M.transform xs 0 q (M.f 0 q)).symm.measurable)
    (fun y => congrArg (weighted _ _ u g) (M.adjust_restore xs 0 q (M.f 0 q) y))

def information (xs : Schedule) (q u g : ι → ℝ) (d : ℝ) :=
  ∫ y, (deriv (fun b => Real.log
    (tilt b (total (precision M.a xs) g) (M.statistic xs q u g y)).toReal) d)^2
      ∂M.positions xs q (direction u g d)

theorem information_line {xs : Schedule} (h : valid xs) (q u g : ι → ℝ) (d : ℝ) :
    M.information xs q u g d = (∑ i, g i ^ 2) * precision M.a xs := by
  rw [Finset.sum_mul]
  exact (M.experiment_line h q u g).fisher d

theorem testing_pair {xs : Schedule} (h : valid xs) (q u v : ι → ℝ) :
    OptimalError (M.positions xs q u) (M.positions xs q v)
      (normalCDF (-Real.sqrt ((∑ i, (v i - u i)^2) * precision M.a xs)/2)) := by
  have he := (M.experiment_line h q u (v-u)).testing 0 1
  rw [show direction u (v-u) 0 = u by ext; simp [direction],
    show direction u (v-u) 1 = v by ext; simp [direction],
    sub_zero,abs_one,neg_one_mul] at he
  rw [Finset.sum_mul]
  exact he

variable [DecidableEq ι]

theorem experiment_axis {xs : Schedule} (h : valid xs) (q u : ι → ℝ) (i : ι) :
    GaussianExperiment (fun d => M.positions xs q (direction u (Pi.single i 1) d))
      (M.statistic xs q u (Pi.single i 1)) (precision M.a xs) := by
  simpa only [total_axis] using M.experiment_line h q u (Pi.single i 1)

theorem information_axis {xs : Schedule} (h : valid xs) (q u : ι → ℝ) (i : ι) (d : ℝ) :
    M.information xs q u (Pi.single i 1) d = precision M.a xs := by
  simpa only [information,total_axis] using (M.experiment_axis h q u i).fisher d

theorem testing_axis {xs : Schedule} (h : valid xs) (q u : ι → ℝ) (i : ι) (d e : ℝ) :
    OptimalError (M.positions xs q (direction u (Pi.single i 1) d))
      (M.positions xs q (direction u (Pi.single i 1) e))
      (normalCDF (-|e-d| * Real.sqrt (precision M.a xs)/2)) :=
  (M.experiment_axis h q u i).testing d e

assert_kernel_only experiment_line
assert_kernel_only information_line
assert_kernel_only testing_pair
assert_kernel_only experiment_axis
assert_kernel_only information_axis
assert_kernel_only testing_axis
end Coupled

end TetraStereo.Engine.RingSaddle.Launch.Parallel
