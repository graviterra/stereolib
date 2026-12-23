import TetraStereo.Engine.RingRotorSplitWidthFirst

/-! # The boundary magnetization identity, with the adjacent shared ratios retained -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width


variable {x : ℕ → ℝ} {α : ℝ}

def fieldRatio (α : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  exp (x j) * ((exp (x (j+1)) + α) / (exp (x j) + α))

/-- The product with zero factors contributes the boundary term one. -/
def surface (α : ℝ) (n : ℕ) (x : ℕ → ℝ) :=
  (√(∑ i : Fin (n+1), (∏ j ∈ Finset.range i.val, fieldRatio α x j)^2))⁻¹

theorem field_product (x : ℕ → ℝ) (ha : 0 ≤ α) (i : ℕ) :
    (∏ j ∈ Finset.range i, fieldRatio α x j) =
      exp (walkSum x i) * (exp (x i)+α)/(exp (x 0)+α) := by
  induction i with
  | zero =>
    simp only [Finset.range_zero,Finset.prod_empty,walkSum,Finset.sum_empty,exp_zero,one_mul]
    rw [div_self (by positivity)]
  | succ i ih =>
    rw [Finset.prod_range_succ,ih,fieldRatio,walkSum_succ,exp_add]
    field_simp

theorem surface_identity (x : ℕ → ℝ) (ha : 0 ≤ α) (n : ℕ) :
    surface α n x = (exp (x 0)+α) / √(∑ i, information α n x i) := by
  have he (i : Fin (n+1)) :
      (∏ j ∈ Finset.range i.val, fieldRatio α x j)^2 =
        information α n x i/(exp (x 0)+α)^2 := by
    rw [field_product x ha,div_pow,mul_pow,information,two_mul,exp_add,← sq,mul_comm]
  unfold surface
  simp_rw [he]
  rw [← Finset.sum_div,sqrt_div (by unfold information; positivity),
    sqrt_sq (by positivity),inv_div]

assert_kernel_only surface_identity
end TetraStereo.Engine.RingSaddle.Width
