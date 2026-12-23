import TetraStereo.Engine.RingRotorSplitMatrixNoisyPath

/-! # Bounded information gives exact equivalence and positive limiting risk -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Launch.Parallel
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

open Bridge Filter Topology
namespace Coupled
variable {ι : Type} [Fintype ι] (M : Coupled ι) (s : ℕ → ℝ × ℝ)

/-- The information for a single normalized launch coordinate. -/
def ceiling := ⨆ n, precision M.a (segment s 0 n)

omit [Fintype ι] in
theorem finite_limit (hs : ∀ i, 0 ≤ (s i).2) (hv : ¬ visible M.a s) :
    Tendsto (fun n => precision M.a (segment s 0 n)) atTop (𝓝 (M.ceiling s)) := by
  rw [← unbounded_iff hs] at hv
  push Not at hv
  obtain ⟨B,hB⟩ := hv
  exact tendsto_atTop_ciSup (prefix_mono hs _ 0)
    ⟨B,by rintro _ ⟨n,rfl⟩; exact (hB n).le⟩

def fullScore (q u g : ι → ℝ) (y : ι → Record) :=
  weighted (terminal (freeStream M.a s) (M.ceiling s)) (M.ceiling s) u g
    (M.adjustAll s 0 q (M.f 0 q) y)

theorem full_line (hs : ∀ i, 0 ≤ (s i).2) (hv : ¬ visible M.a s) (q u g : ι → ℝ) :
    GaussianExperiment (fun d => M.full s q (direction u g d))
      (M.fullScore s q u g) (total (M.ceiling s) g) := by
  have he := parallel ((free_prefixes M.a hs).of_limit (M.finite_limit s hs hv)) u g
  simp_rw [M.full_law]
  exact he.transfer (M.transformAll s 0 q (M.f 0 q)).measurable
    (he.meas.comp (M.transformAll s 0 q (M.f 0 q)).symm.measurable)
    (fun y => congrArg (weighted _ _ u g) (M.adjust_restore_all s 0 q (M.f 0 q) y))

theorem bounded (hs : ∀ i, 0 ≤ (s i).2) (hv : ¬ visible M.a s) (q u v : ι → ℝ) :
    let err := normalCDF (-Real.sqrt ((∑ i, (v i - u i)^2) * M.ceiling s)/2)
    M.full s q u ≪ M.full s q v ∧ 0 < err ∧
      OptimalError (M.full s q u) (M.full s q v) err := by
  have he := M.full_line s hs hv q u (v-u)
  have h₀ : direction u (v-u) 0 = u := by ext; simp [direction]
  have h₁ : direction u (v-u) 1 = v := by ext; simp [direction]
  refine ⟨?_,normalCDF_pos _,?_⟩
  · have ha := he.relative 0 1
    rw [h₀,h₁] at ha
    rw [ha]
    exact withDensity_absolutelyContinuous _ _
  · have ht := he.testing 0 1
    rw [h₀,h₁,sub_zero,abs_one,neg_one_mul] at ht
    rw [Finset.sum_mul]
    exact ht

assert_kernel_only finite_limit
assert_kernel_only full_line
assert_kernel_only bounded
end Coupled

end TetraStereo.Engine.RingSaddle.Launch.Parallel
