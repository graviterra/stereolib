import TetraStereo.Engine.RingRotorSplitArcShape

/-! # Unit vectors for the two-anchor rotation -/
set_option autoImplicit false
noncomputable section
open Real Set Filter
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Spectral
open Profile
open TetraStereo.Engine.RingSaddle.Profile (model energy Matches)

def leftWeight (x : ℝ) := 1 / √(rise x)
def rightWeight (x : ℝ) := exp x / √(rise x)

theorem weight_unit (x : ℝ) :
    leftWeight x ^ 2 + rightWeight x ^ 2 = 1 := by
  rw [leftWeight,rightWeight,div_pow,div_pow,← add_div,sq_sqrt (rise_pos x).le,
    one_pow,← show rise x = 1+exp x ^ 2 from rfl, div_self (rise_pos x).ne']

theorem weight_bounds (x : ℝ) :
    leftWeight x ∈ Icc (0:ℝ) 1 ∧ rightWeight x ∈ Icc (0:ℝ) 1 := by
  have hl : 0 ≤ leftWeight x := by unfold leftWeight; positivity
  have hr : 0 ≤ rightWeight x := by unfold rightWeight; positivity
  exact ⟨⟨hl,by nlinarith [weight_unit x,sq_nonneg (rightWeight x)]⟩,
    ⟨hr,by nlinarith [weight_unit x,sq_nonneg (leftWeight x)]⟩⟩

theorem kernel_dot (x y : ℝ) : rotationKernel x y =
    leftWeight x * leftWeight y + rightWeight x * rightWeight y := by
  unfold leftWeight rightWeight rotationKernel
  rw [div_mul_div_comm,div_mul_div_comm,← add_div,one_mul]

theorem kernel_le_one (x y : ℝ) : rotationKernel x y ≤ 1 := by
  rw [kernel_dot]
  nlinarith [weight_unit x,weight_unit y,sq_nonneg (leftWeight x-leftWeight y),
    sq_nonneg (rightWeight x-rightWeight y)]

theorem weight_endpoints (x : ℝ) :
    rightWeight x ≤ exp x ∧ leftWeight x ≤ exp (-x) ∧
    1-leftWeight x ≤ exp x ∧ 1-rightWeight x ≤ exp (-x) := by
  have ha : 1 ≤ √(rise x) := by
    apply Real.le_sqrt_of_sq_le
    unfold rise
    nlinarith [sq_nonneg (exp x)]
  have hb : exp x ≤ √(rise x) := Real.le_sqrt_of_sq_le (by unfold rise; linarith)
  have hp : rightWeight x ≤ exp x := div_le_self (exp_pos _).le ha
  have hq : leftWeight x ≤ exp (-x) := by
    rw [leftWeight,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) hb
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := weight_bounds x
  have hh : 1 ≤ leftWeight x + rightWeight x := by
    nlinarith [weight_unit x,mul_nonneg h₁ h₃]
  exact ⟨hp,hq,by linarith,by linarith⟩

theorem kernel_left (x y : ℝ) :
    leftWeight y - exp x ≤ rotationKernel x y := by
  rw [kernel_dot]
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := weight_bounds y
  nlinarith [(weight_endpoints x).2.2.1,
    mul_nonneg (sub_nonneg.mpr (weight_bounds x).1.2) (sub_nonneg.mpr h₂),
    mul_nonneg (weight_bounds x).2.1 h₃]

theorem kernel_right (x y : ℝ) :
    rightWeight x - exp (-y) ≤ rotationKernel x y := by
  rw [kernel_dot]
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := weight_bounds x
  nlinarith [(weight_endpoints y).2.2.2,
    mul_nonneg (sub_nonneg.mpr (weight_bounds y).2.2) (sub_nonneg.mpr h₄),
    mul_nonneg (weight_bounds y).1.1 h₁]

theorem kernel_pair (x y : ℝ) : rotationKernel x y ≤ exp x + exp (-y) := by
  rw [kernel_dot,add_comm (exp x)]
  exact add_le_add ((mul_le_of_le_one_left (weight_bounds y).1.1 (weight_bounds x).1.2).trans
    (weight_endpoints y).2.1) ((mul_le_of_le_one_right (weight_bounds x).2.1
      (weight_bounds y).2.2).trans (weight_endpoints x).1)

assert_kernel_only weight_unit
assert_kernel_only kernel_left
assert_kernel_only kernel_right
assert_kernel_only kernel_pair
end TetraStereo.Engine.RingSaddle.Spectral
