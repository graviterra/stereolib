import TetraStereo.KernelOnly
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Analytic continuation of the doubled-drift experiment -/
set_option autoImplicit false
noncomputable section
open Filter Complex Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Spectrum

variable {r : ℕ → ℝ}

lemma quadratic {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖cosh z - 1‖ ≤ ‖z‖^2 := by
  have hn := norm_exp_sub_one_sub_id_le (x := -z) (by simpa)
  have hp := norm_exp_sub_one_sub_id_le hz
  rw [norm_neg] at hn
  rw [show cosh z - 1 = ((exp z-1-z)+(exp (-z)-1- -z))/2 by rw [cosh]; ring,
    norm_div,Complex.norm_ofNat]
  exact (div_le_iff₀ (by norm_num)).mpr
    ((norm_add_le _ _).trans (by linarith))

def factor (r : ℕ → ℝ) (j : ℕ) (z : ℂ) := cosh (z*r j) - 1

lemma majorize (hr : Summable (fun i => (r i)^2)) (a : ℝ) :
    ∀ᶠ i in atTop, ∀ z ∈ Metric.ball (0:ℂ) a, ‖factor r i z‖ ≤ a^2 * (r i)^2 := by
  have ht := hr.tendsto_atTop_zero.const_mul (a^2)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with i hi z hz
  have hu : ‖z‖ < a := by simpa using hz
  have h : ‖z * (r i:ℂ)‖^2 ≤ a^2 * (r i)^2 := by
    rw [norm_mul,mul_pow, norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hu.le _) (sq_nonneg _)
  apply le_trans (quadratic _) h
  have hl := h.trans_lt hi
  nlinarith

def prod (r : ℕ → ℝ) (z : ℂ) := ∏' i, cosh (z*r i)

theorem entire (hr : Summable (fun i => (r i)^2)) :
    Differentiable ℂ (prod r) := by
  intro z
  let a := ‖z‖+1
  have h := Summable.hasProdLocallyUniformlyOn_nat_one_add (f := factor r)
    (Metric.isOpen_ball (x := (0:ℂ)) (ε := a)) (hr.mul_left (a^2)) (majorize hr a)
    (fun i => by unfold factor; fun_prop)
  have he := h.tendstoLocallyUniformlyOn_finsetRange.differentiableOn
    (Eventually.of_forall (fun i => by unfold factor Complex.cosh; apply Differentiable.differentiableOn; fun_prop)) Metric.isOpen_ball
  have hd := he.differentiableAt (Metric.isOpen_ball.mem_nhds
    (show z ∈ Metric.ball (0:ℂ) a by simp [a]))
  simpa only [prod,factor,add_sub_cancel] using hd

theorem control (hr : Summable (fun i => (r i)^2)) (z : ℂ) :
    Summable (fun i => ‖factor r i z‖) := by
  refine (hr.mul_left ((‖z‖+1)^2)).of_norm_bounded_eventually_nat ?_
  filter_upwards [majorize hr (‖z‖+1)] with i hi
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hi z (by simp)

theorem nonzero (hr : Summable (fun i => (r i)^2)) {z : ℂ}
    (h : ∀ i, cosh (z*r i) ≠ 0) : prod r z ≠ 0 := by
  simpa only [prod,factor,add_sub_cancel] using tprod_one_add_ne_zero_of_summable
    (f := fun i => factor r i z) (by simpa [factor]) (control hr z)

theorem multiply (hr : Summable (fun i => (r i)^2)) (z : ℂ) :
    Multipliable (fun i => cosh (z*r i)) := by
  simpa only [factor,add_sub_cancel] using multipliable_one_add_of_summable (control hr z)

assert_kernel_only entire
assert_kernel_only nonzero
end TetraStereo.Engine.RingSaddle.Spectrum
