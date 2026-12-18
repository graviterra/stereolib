import TetraStereo.Combinatorics.UniversalMolClarParityAnalytic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # An analytic determinant for a coordinate Jacobian -/
namespace TetraStereo.Clar.Parity
open Finset
open scoped Classical Topology ComplexConjugate ContDiff Pointwise
noncomputable section
variable {ι : Type*} [Fintype ι] {F : Space ι → Space ι} {x : Space ι}

def matrixOf (L : Space ι →L[ℝ] Space ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => L (axis j) i

def jacobian (F : Space ι → Space ι) (z : Space ι) : ℝ :=
  (matrixOf (fderiv ℝ F z)).det

theorem matrixOf_mul (L : Space ι →L[ℝ] Space ι) (z : Space ι) :
    (matrixOf L).mulVec z = L z := by
  funext i
  have h := congrArg (fun w => L w i) (axis_span z)
  simpa only [matrixOf,Matrix.mulVec,dotProduct,Matrix.of_apply,map_sum,sum_apply,map_smul,
    Pi.smul_apply,smul_eq_mul,mul_comm] using h

theorem jacobian_id (p : HasFDerivAt F (ContinuousLinearMap.id ℝ _) x) :
    jacobian F x = 1 := by
  have k : matrixOf (ContinuousLinearMap.id ℝ (Space ι)) = 1 := by
    ext i j
    exact (Matrix.one_apply (i := i) (j := j)).symm
  rw [jacobian,p.fderiv,k,Matrix.det_one]

theorem jacobian_injective (p : jacobian F x ≠ 0) :
    Function.Injective (fderiv ℝ F x) := by
  have u := (Matrix.isUnit_iff_isUnit_det (matrixOf (fderiv ℝ F x))).mpr (isUnit_iff_ne_zero.mpr p)
  intro y z h
  exact Matrix.mulVec_injective_of_isUnit u (by rwa [matrixOf_mul,matrixOf_mul])

theorem jacobian_analytic (c : ContDiff ℝ ω F) : ContDiff ℝ ω (jacobian F) := by
  have g : ContDiff ℝ ω (fderiv ℝ F) := c.fderiv_right le_top
  unfold jacobian matrixOf
  simp only [Matrix.det_apply',Matrix.of_apply]
  fun_prop

assert_kernel_only jacobian_analytic
end
end TetraStereo.Clar.Parity
