import TetraStereo.Engine.RingRotorSplitArcPace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Uniform local crossing estimate for a spectral Gaussian curve -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.Experiment
open Launch.FiniteShift
variable {ι : Type} [Fintype ι] (E : Experiment ι)

def odds (s t : ℝ) := (standard (ι ⊕ ι)).real {w | E.Z s w * E.Z t w < 0}

theorem angle_zero {a b : ℕ → ℝ} {x : ℝ} (ha : Tendsto a atTop (𝓝 x))
    (hb : Tendsto b atTop (𝓝 x)) :
    Tendsto (fun n => E.theta (a n) (b n)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => E.covariance (a n) (b n)) atTop (𝓝 (E.covariance x x)) := by
    simp only [← E.vector_inner]
    exact tendsto_finset_sum _ fun i _ =>
      (((E.vector_diff i).continuous.tendsto x).comp ha).mul
        (((E.vector_diff i).continuous.tendsto x).comp hb)
  have hx : E.covariance x x = 1 := by
    rw [← E.vector_inner]
    simp_rw [← sq]
    exact E.vector_energy x
  rw [hx] at hi
  simpa only [arccos_one,Function.comp_def,theta] using (continuous_arccos.tendsto 1).comp hi

theorem local_rate {a b : ℕ → ℝ} {x : ℝ} (ha : Tendsto a atTop (𝓝 x))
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

theorem mesh_tol (s t : ℝ) {ε : ℝ} (hε : 0 < ε) :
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
end TetraStereo.Engine.RingSaddle.Spectral.Experiment
