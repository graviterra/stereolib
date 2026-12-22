import TetraStereo.Engine.RingRotorSplitArcSwing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Infinitesimal sign change rate under a shared Gaussian bath -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Spectral

lemma squeeze_slope {f : ℝ → ℝ} (hd : Differentiable ℝ f) (hc : Continuous (deriv f))
    {a b : ℕ → ℝ} {x : ℝ} (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 x))
    (hlt : ∀ n, a n < b n) :
    Tendsto (fun n => (f (b n)-f (a n))/(b n-a n)) atTop (𝓝 (deriv f x)) := by
  choose c hmem he using fun n => exists_deriv_eq_slope f (hlt n) hd.continuous.continuousOn
    hd.differentiableOn
  have hh : Tendsto c atTop (𝓝 x) := tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb
    (fun n => (hmem n).1.le) (fun n => (hmem n).2.le)
  exact ((hc.tendsto x).comp hh).congr (fun n => he n)

namespace Experiment
open Launch.FiniteShift
variable {ι : Type} [Fintype ι] (E : Experiment ι)
def pace (s : ℝ) := √(E.response s*(1-E.response s))/π

theorem pace_cont : Continuous E.pace := by
  have h : Continuous E.response := continuous_iff_continuousAt.mpr fun s =>
    (E.response_deriv s).continuousAt
  exact (h.mul (continuous_const.sub h)).sqrt.div_const _

theorem vector_diff (i : ι ⊕ ι) : Differentiable ℝ (fun x => E.vector x i) := by
  intro s
  cases i with
  | inl i => exact (E.velocity_deriv i s).differentiableAt
  | inr i => exact (E.displacement_deriv i s).differentiableAt

theorem vector_smooth (i : ι ⊕ ι) : Continuous (deriv (fun x => E.vector x i)) := by
  have hr : Continuous E.response := continuous_iff_continuousAt.mpr fun s =>
    (E.response_deriv s).continuousAt
  have hp (j : ι) : Continuous (E.p j) := continuous_iff_continuousAt.mpr fun s =>
    (fraction_deriv (E.eig_pos j) s).continuousAt
  cases i with
  | inl j =>
    change Continuous (deriv (E.velocity j))
    rw [show deriv (E.velocity j) = _ from funext fun s => (E.velocity_deriv j s).deriv]
    exact ((continuous_const.mul (hp j)).sub hr).mul (E.vector_diff (.inl j)).continuous
  | inr j =>
    change Continuous (deriv (E.displacement j))
    rw [show deriv (E.displacement j) = _ from funext fun s => (E.displacement_deriv j s).deriv]
    exact (((continuous_const.mul (hp j)).sub hr).sub continuous_const).mul
      (E.vector_diff (.inr j)).continuous

def secant (a b : ℝ) := ∑ i, ((E.vector b i-E.vector a i)/(b-a))^2

theorem secant_limit {a b : ℕ → ℝ} {x : ℝ} (ha : Tendsto a atTop (𝓝 x))
    (hb : Tendsto b atTop (𝓝 x)) (hlt : ∀ n, a n < b n) :
    Tendsto (fun n => E.secant (a n) (b n)) atTop (𝓝 (E.response x*(1-E.response x))) := by
  have he : ∑ i, deriv (fun y => E.vector y i) x ^ 2 = E.response x*(1-E.response x) := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact E.score_speed x
  rw [← he]
  exact tendsto_finset_sum _ fun i _ =>
    (squeeze_slope (E.vector_diff i) (E.vector_smooth i) ha hb hlt).pow 2

lemma secant_eq (a b : ℝ) :
    E.secant a b = (2-2*E.covariance a b)/(b-a)^2 := by
  simp only [secant, div_pow, ← Finset.sum_div]
  have he := E.quadratic a b (-1) 1
  unfold Launch.FiniteShift.energy at he
  simp only [neg_one_mul,one_mul,neg_add_eq_sub] at he
  rw [he]
  ring

def theta (a b : ℝ) := arccos (E.covariance a b)

lemma chord {a b : ℝ} (h : a < b) :
    √(E.secant a b) = E.theta a b/(b-a)*sinc (E.theta a b / 2) := by
  let θ := E.theta a b / 2
  have hθ : 0 ≤ θ := div_nonneg (arccos_nonneg _) (by norm_num)
  have hp : θ ≤ π := (half_le_self (arccos_nonneg _)).trans (arccos_le_pi _)
  have he : cos (2*θ) = E.covariance a b := by
    unfold θ theta
    rw [mul_div_cancel₀ _ two_ne_zero,cos_arccos (E.covariance_abs a b).1 (E.covariance_abs a b).2]
  rw [cos_two_mul'] at he
  have hi : 2-2*E.covariance a b = (2*sin θ)^2 := by rw [← he]; nlinarith [cos_sq_add_sin_sq θ]
  rw [E.secant_eq, hi, ← div_pow, Real.sqrt_sq (div_nonneg
    (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi hθ hp)) (sub_nonneg.mpr h.le))]
  have hs : θ * sinc θ = sin θ := by
    by_cases h0 : θ = 0
    · simp [h0]
    rw [sinc_of_ne_zero h0, mul_div_cancel₀ _ h0]
  rw [← hs]; unfold θ; ring

assert_kernel_only chord
assert_kernel_only secant_limit
end Experiment
end TetraStereo.Engine.RingSaddle.Spectral
