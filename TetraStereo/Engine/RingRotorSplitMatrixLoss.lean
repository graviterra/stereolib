import TetraStereo.Engine.RingRotorSplitMatrixRisk
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Data processing for a squared square-root discrepancy by a quadratic witness -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp


def Loss (a b c : ℝ) := ∀ u : ℝ, 0 ≤ a*(u*u) + (c-a-b)*u + b
namespace Loss

variable {a b c d e f : ℝ}

theorem exact (x y : ℝ) : Loss (x^2) (y^2) ((y-x)^2) := by
  intro u
  nlinarith only [sq_nonneg (x*u-y)]

theorem mul (h : Loss a b c) (hd : 0 ≤ d) : Loss (d*a) (d*b) (d*c) := by
  intro u
  linarith only [mul_nonneg hd (h u)]

theorem add (h : Loss a b c) (h' : Loss d e f) : Loss (a+d) (b+e) (c+f) := by
  intro u
  linarith only [h u,h' u]

theorem bound (h : Loss a b c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√b - √a)^2 ≤ c := by
  have he := discrim_le_zero h
  unfold discrim at he
  have hh : (a+b-c)^2 ≤ (2 * (√a * √b))^2 := by
    rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb]
    nlinarith only [he]
  have hu : a+b-c ≤ 2 * (√a * √b) := le_of_sq_le_sq hh (by positivity)
  rw [sub_sq,sq_sqrt ha,sq_sqrt hb]
  linarith

theorem mix {A B C : ℝ → ℝ} (ha : Integrable A) (hb : Integrable B) (hc : Integrable C)
    (h : ∀ z, Loss (A z) (B z) (C z)) : Loss (∫ z, A z) (∫ z, B z) (∫ z, C z) := by
  intro u
  have hf : Integrable (fun z => C z - A z) := hc.sub ha
  have hg : Integrable (fun z => C z - A z - B z) := hf.sub hb
  have hh : Integrable (fun z => A z*(u*u)+(C z-A z-B z)*u) :=
    (ha.mul_const _).add (hg.mul_const _)
  have hp : 0 ≤ ∫ z, A z*(u*u)+(C z-A z-B z)*u+B z := integral_nonneg (fun z => h z u)
  rw [integral_add hh hb,integral_add (ha.mul_const _) (hg.mul_const _),
    integral_mul_const,integral_mul_const,integral_sub hf hb,integral_sub hc ha] at hp
  exact hp

assert_kernel_only mix
assert_kernel_only bound
end Loss
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
