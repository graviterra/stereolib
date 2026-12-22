import TetraStereo.Engine.RingRotorSplitMatrixMarginal

/-! # A compact tent and its compensated dilation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust


namespace Tent

def peak (x : ℝ) := max (1-|x-2|) 0
def diff (t x : ℝ) := peak x - |t| * peak (t*x)
def primitive (t x : ℝ) := ∫ y in (-3:ℝ)..x, diff t y
def envelope (t x : ℝ) := (2+t^2) * max (5-|x|) 0

theorem continuous_peak : Continuous peak := by unfold peak; fun_prop

theorem peak_nonneg (x : ℝ) : 0 ≤ peak x := le_max_right _ _

theorem peak_le (x : ℝ) : peak x ≤ 1 :=
  max_le (sub_le_self _ (abs_nonneg _)) zero_le_one

lemma interior {x : ℝ} (h : peak x ≠ 0) : 1 < x ∧ x < 3 := by
  have he : 0 < 1 - |x-2| := lt_of_not_ge (fun hh => h (max_eq_right hh))
  have hb := abs_lt.mp (show |x-2| < 1 by linarith)
  constructor <;> linarith

theorem peak_off {x : ℝ} (hx : 3 ≤ |x|) : peak x = 0 := by
  by_contra h
  obtain ⟨hl,hu⟩ := interior h
  rw [abs_of_pos (by linarith : 0 < x)] at hx
  linarith

theorem peak_compact : HasCompactSupport peak :=
  HasCompactSupport.intro (isCompact_Icc (a := 1) (b := 3)) fun _ hx =>
    by_contra fun h => hx ⟨(interior h).1.le,(interior h).2.le⟩

theorem peak_lip (x y : ℝ) : |peak x - peak y| ≤ |x-y| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact (abs_abs_sub_abs_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])

theorem diff_lip (t x y : ℝ) : |diff t x - diff t y| ≤ (1+t^2)*|x-y| := by
  rw [diff,diff,sub_sub_sub_comm,← mul_sub,add_mul,one_mul]
  refine (abs_sub _ _).trans (add_le_add (peak_lip _ _) ?_)
  rw [abs_mul,abs_abs]
  refine (mul_le_mul_of_nonneg_left (peak_lip _ _) (abs_nonneg _)).trans_eq ?_
  rw [← mul_sub,abs_mul,← mul_assoc,← sq,sq_abs]

theorem diff_bound (t x : ℝ) : |diff t x| ≤ 2+t^2 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_abs,abs_of_nonneg (peak_nonneg _),abs_of_nonneg (peak_nonneg _)]
  have h := mul_le_of_le_one_right (abs_nonneg t) (peak_le (t*x))
  nlinarith [peak_le x,sq_nonneg (|t|-1),sq_abs t]

theorem diff_continuous (t : ℝ) : Continuous (diff t) := by unfold diff peak; fun_prop

variable {t : ℝ} (ht : 1 ≤ |t|)
include ht

lemma nonzero : t ≠ 0 := abs_pos.mp (zero_lt_one.trans_le ht)

theorem diff_off {x : ℝ} (hx : 3 ≤ |x|) : diff t x = 0 := by
  have he : 3 ≤ |t*x| := by
    rw [abs_mul]
    exact hx.trans (le_mul_of_one_le_left (abs_nonneg _) ht)
  simp [diff,peak_off hx,peak_off he]

theorem cancellation : (∫ x, diff t x) = 0 := by
  have hf := continuous_peak.integrable_of_hasCompactSupport (μ := volume) peak_compact
  unfold diff
  rw [integral_sub hf ((hf.comp_mul_left' (nonzero ht)).const_mul _),integral_const_mul,
    Measure.integral_comp_mul_left,smul_eq_mul,abs_inv,
    mul_inv_cancel_left₀ (abs_ne_zero.mpr (nonzero ht)),sub_self]

assert_kernel_only cancellation
assert_kernel_only diff_lip
end Tent
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
