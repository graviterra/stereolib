import TetraStereo.Engine.RingRotorSplitPowerJoint
import Mathlib.Algebra.Module.Submodule.Basic

/-! # The finite-cost shifts form a linear subspace -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Power

variable {κ s : ℝ}

theorem enlarge (hk : κ ≤ 2) (hs : 0 ≤ s) {a : ℝ} (ha : 1 ≤ a) (t : ℝ) :
    cost κ s (a*t) ≤ a^2*cost κ s t := by
  by_cases he : t = 0
  · simp [he,cost]
  have ha' : 0 < a := lt_of_lt_of_le one_pos ha
  have ht := abs_pos.mpr he
  have h : s+|t| ≤ s+|a*t| := by
    rw [abs_mul,abs_of_pos ha']
    exact add_le_add le_rfl (le_mul_of_one_le_left ht.le ha)
  rw [cost,cost,mul_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity) h (by linarith))

theorem scalar_bound (hk : 0 ≤ κ) (hu : κ ≤ 2) (hs : 0 ≤ s) (a t : ℝ) :
    cost κ s (a*t) ≤ (max 1 |a|)^2 * cost κ s t := by
  refine (cost_mono hk hu hs ?_).trans (enlarge hu hs (le_max_left _ _) t)
  rw [abs_mul,abs_mul,abs_of_nonneg (le_max_of_le_left zero_le_one)]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

theorem plus_bound (hk : 0 ≤ κ) (hu : κ ≤ 2) (hs : 0 ≤ s) (t z : ℝ) :
    cost κ s (t+z) ≤ 4 * (cost κ s t + cost κ s z) := by
  have h := (two_rows (t := t) (u := z) hk hu hs).1
  have hh : |t+z| ≤ |2*(max |t| |z|)| := by
    apply (abs_add_le _ _).trans
    have hm : 0 ≤ max |t| |z| := le_max_of_le_left (abs_nonneg _)
    rw [abs_of_nonneg (mul_nonneg zero_le_two hm)]
    linarith [le_max_left |t| |z|,le_max_right |t| |z|]
  refine (cost_mono hk hu hs hh).trans ?_
  have ha := enlarge hu hs (show (1:ℝ) ≤ 2 by norm_num) (max |t| |z|)
  linarith

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def shifts (b : ℕ → E →ₗ[ℝ] ℝ) {s : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hk : 0 ≤ κ) (hu : κ ≤ 2) : Submodule ℝ E where
  carrier := {v | Summable fun i => cost κ (s i) (b i v)}
  zero_mem' := by simp [cost]
  add_mem' := by
    intro v w hv hw
    change Summable (fun i => cost κ (s i) (b i v)) at hv
    change Summable (fun i => cost κ (s i) (b i w)) at hw
    refine Summable.of_nonneg_of_le (fun i => cost_nonneg (hs i) _ _) ?_
      ((hv.add hw).mul_left 4)
    intro i
    rw [map_add]
    exact plus_bound hk hu (hs i) _ _
  smul_mem' := by
    intro c v hv
    change Summable (fun i => cost κ (s i) (b i v)) at hv
    refine Summable.of_nonneg_of_le (fun i => cost_nonneg (hs i) _ _) ?_
      (hv.mul_left ((max 1 |c|)^2))
    intro i
    rw [map_smul,smul_eq_mul]
    exact scalar_bound hk hu (hs i) _ _

assert_kernel_only enlarge
assert_kernel_only scalar_bound
assert_kernel_only plus_bound
end TetraStereo.Engine.RingSaddle.Power
