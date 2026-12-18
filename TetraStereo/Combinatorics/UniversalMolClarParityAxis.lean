import TetraStereo.Combinatorics.UniversalMolClarParityCone
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # A coordinate pointing up in the norm observable -/
namespace TetraStereo.Clar.Parity
open Metric Filter Finset
open scoped Classical Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {k : ι} {F : Space ι → Space ι}
  {A : Space ι ≃L[ℝ] Space ι} {y : Space ι}

def positive (ι : Type*) : Set (Space ι) := {z | ∀ i, 0 < z i}

theorem positive_open (ι : Type*) [Fintype ι] : IsOpen (positive ι) := by
  have e : positive ι = ⋂ i, {z : Space ι | 0 < z i} := by
    ext z;simp [positive]
  rw [e]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_apply _)

theorem axis_span (y : Space ι) : ∑ i, y i • axis i = y := by
  funext j
  simp [sum_apply,axis]

theorem radial (d : HasFDerivAt F A.toContinuousLinearMap y)
    (hom : ∀ r : ℝ, F (r • y) = (r * r) • F y) : A y = (2:ℝ) • F y := by
  have p : HasDerivAt (fun t : ℝ => t • y) y 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const y
  have q : HasDerivAt (fun t : ℝ => F (t • y)) (A y) 1 :=
    HasFDerivAt.comp_hasDerivAt (l := F) (l' := A.toContinuousLinearMap) _
      (show HasFDerivAt F A.toContinuousLinearMap ((1:ℝ) • y) by simpa using d) p
  have g := hasDerivAt_id' (1:ℝ)
  have r : HasDerivAt (fun t : ℝ => F (t • y)) ((2:ℝ) • F y) 1 := by
    simp_rw [hom]
    simpa [one_add_one_eq_two] using (g.mul g).smul_const (F y)
  exact q.unique r

theorem axis_up (d : HasFDerivAt F A.toContinuousLinearMap y)
    (hom : ∀ r : ℝ, F (r • y) = (r * r) • F y) (hy : y ∈ positive ι)
    (live : 0 < F y k) : ∃ j : ι, 0 < A (axis j) k := by
  by_contra! down
  have p : ∑ i, y i * A (axis i) k ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hy i).le (down i)
  have e := congrArg (fun w => A w k) (axis_span y)
  simp only [map_sum,sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,radial d hom] at e
  linarith

assert_kernel_only axis_up
end
end TetraStereo.Clar.Parity
