import TetraStereo.Engine.RingRotorSplitLadderSecant

/-! # Angular speed from continuous paths and two-point laws -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral
open Inverse Arc
open TetraStereo.Engine.RingSaddle.Profile (energy slope Admissible energy_analytic)
open TetraStereo.Engine.RingSaddle.Profile.Block (angular angular_cont)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

namespace ScoreCurve
variable (E : ScoreCurve μ)
open Mesh
variable {s t : ℝ}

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
  rw [secant, hi, ← div_pow, Real.sqrt_sq (div_nonneg
    (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi hθ hp)) (sub_nonneg.mpr h.le))]
  have hs : θ * sinc θ = sin θ := by
    by_cases h0 : θ = 0
    · simp [h0]
    rw [sinc_of_ne_zero h0, mul_div_cancel₀ _ h0]
  rw [← hs]; unfold θ; ring

assert_kernel_only chord

def odds (s t : ℝ) := μ.real {w | E.Z s w * E.Z t w < 0}

theorem angle_zero {a b : ℕ → ℝ} {x : ℝ} (ha : Tendsto a atTop (𝓝 x))
    (hb : Tendsto b atTop (𝓝 x)) :
    Tendsto (fun n => E.theta (a n) (b n)) atTop (𝓝 0) := by
  have hc := (energy_analytic E.good.analytic E.good.positive x).continuousAt
  have hc' := hc.tendsto.comp hb
  have hd := hc.tendsto.comp ha
  have hm : ContinuousAt (fun p : ℝ × ℝ => mix p.1 p.2) (0,0) := by
    unfold mix
    fun_prop (disch := positivity)
  have hi : Tendsto (fun n => E.covariance (a n) (b n)) atTop (𝓝 1) := by
    have h0 : mix 0 0 = 1 := by norm_num [mix]
    rw [← h0]
    have hh : Tendsto (fun n => (b n - a n, energy E.K (b n) - energy E.K (a n))) atTop
        (𝓝 ((0:ℝ),(0:ℝ))) :=
      Tendsto.prodMk_nhds (by simpa using hb.sub ha) (by simpa using hc'.sub hd)
    exact hm.tendsto.comp hh
  simpa only [arccos_one,Function.comp_def,theta] using (continuous_arccos.tendsto 1).comp hi

theorem local_rate [IsProbabilityMeasure μ] {a b : ℕ → ℝ} {x : ℝ} (ha : Tendsto a atTop (𝓝 x))
    (hb : Tendsto b atTop (𝓝 x)) (hlt : ∀ n, a n < b n) :
    Tendsto (fun n => E.odds (a n) (b n) / (b n - a n)) atTop (𝓝 (E.pace x)) := by
  have ht := (E.angle_zero ha hb).div_const 2
  have hu : Tendsto (fun n => sinc (E.theta (a n) (b n)/2)) atTop (𝓝 1) := by
    simpa using (continuous_sinc.tendsto _).comp ht
  have h := (((E.secant_limit ha hb hlt).sqrt.div hu one_ne_zero).div_const π)
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hu.eventually_ne one_ne_zero] with n hn
  simp only [Pi.div_apply,odds,E.velocity_opposite,E.chord (hlt n), mul_div_cancel_right₀ _ hn]
  unfold theta
  ring

def primitive (s x : ℝ) := ∫ y in s..x, E.pace y

theorem primitive_deriv (s x : ℝ) : HasDerivAt (E.primitive s) (E.pace x) x :=
  intervalIntegral.integral_hasDerivAt_right (E.pace_cont.intervalIntegrable _ _)
    E.pace_cont.aestronglyMeasurable.stronglyMeasurableAtFilter E.pace_cont.continuousAt

theorem mesh_tol [IsProbabilityMeasure μ] (s t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : ℝ, s ≤ a → a < b → b ≤ t → b-a ≤ δ →
    |E.odds a b - (E.primitive s b - E.primitive s a)| ≤ ε*(b-a) := by
  by_contra! hh
  choose a b ha hlt hb hsmall hbig using fun n : ℕ =>
    hh (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨x,_,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ n, a n ∈ Icc s t from fun n => ⟨ha n,(hlt n).le.trans (hb n)⟩)
  have hd : Tendsto (fun n => b n - a n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => sub_nonneg.mpr (hlt n).le) hsmall
  have hl : Tendsto (b ∘ φ) atTop (𝓝 x) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (hd.comp hφ.tendsto_atTop).add hlim
  have hp : deriv (E.primitive s) = E.pace :=
    funext fun y => (E.primitive_deriv s y).deriv
  have hq := squeeze_slope (f := E.primitive s)
    (fun y => (E.primitive_deriv s y).differentiableAt) (by rw [hp]; exact E.pace_cont)
    hlim hl (fun n => hlt (φ n))
  rw [hp] at hq
  have hr := ((E.local_rate hlim hl (fun n => hlt (φ n))).sub hq).abs
  rw [sub_self,abs_zero] at hr
  obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds hε)).exists
  simp only [Function.comp_apply, ← sub_div, abs_div, abs_of_pos (sub_pos.mpr (hlt (φ n)))] at hn
  exact (not_lt_of_ge ((div_lt_iff₀ (sub_pos.mpr (hlt (φ n)))).mp hn).le) (hbig (φ n))

assert_kernel_only mesh_tol
end ScoreCurve
end TetraStereo.Engine.RingSaddle.Spectral
