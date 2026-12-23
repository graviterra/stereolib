import TetraStereo.Engine.RingRotorSplitArcTrajectory
import TetraStereo.Engine.RingRotorSplitGapsOrdered

/-! # Exponentially small angular speed on steady intervals
The square root in the Rice density requires a finer estimate than
convergence to zero of the two ordinary switch-count integrals. -/
set_option autoImplicit false
noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock
variable {K : ℕ → Curve} {L C : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {α l h z v δ : ℝ} {f : ℝ → ℝ}

def angular (K : Curve) (x : ℝ) := √(slope K x * (1-slope K x)) / π

theorem angular_cont {F : Curve} (h : Admissible F) : Continuous (angular F) := by
  have hs : Continuous (slope F) :=
    continuous_iff_continuousAt.mpr fun x => (h.analytic_slope x).continuousAt
  exact (hs.mul (continuous_const.sub hs)).sqrt.div_const _

theorem SteadyAt.slow (hr : SteadyAt f z) (ha : 0 < α)
    (ht : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) (hd : 0 < δ) :
    ∃ U : Set ℝ, z ∈ U ∧ IsOpen U ∧ ∀ᶠ n in atTop, ∀ y ∈ U,
      L n * angular (response ha S N n) (y*L n) < δ := by
  obtain ⟨high,U,T,a,b,p,q,hu,hk,hx,hy,hs⟩ := hr
  have x := hx.rates ht hf le_rfl hu ha.le
  rw [cut_zero] at x
  obtain ⟨j,k,hj,hk',hh⟩ := hs.fast ht.large x (hy.rates ht hf hu.le hk ha.le)
  obtain ⟨e,he,he'⟩ := hh 1
  let r := e/5
  have hp : 0 < r := by unfold r; positivity
  have hlim : Tendsto (fun n => L n * (exp (-r*L n)/π)) atTop (𝓝 0) := by
    have t := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (ht.large.const_mul_atTop hp)).div_const (r*π)
    rw [zero_div] at t
    refine t.congr fun n => ?_
    simp only [Function.comp_apply,pow_one,neg_mul]
    field_simp
  refine ⟨Ioo j k,⟨hj,hk'⟩,isOpen_Ioo,?_⟩
  filter_upwards [cut_order ht le_rfl hu,cut_order ht hu.le hk,
    cut_covers hN (hu.trans hk).le,first_covered hN,he',
    (decay hp ht.large).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hlim.eventually (gt_mem_nhds hd)] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [cut_zero] at h₁
  let w := exp (-r*L n)
  have hw : 0 < w := exp_pos _
  have hw' : w^2 ≤ 1 := pow_le_one₀ hw.le (by change w < 1/2 at h₆; linarith)
  have hl : exp (-e*L n) < (w^2)^2/2 := by
    rw [show exp (-e*L n) = w^4*w by
      unfold w r
      rw [← Real.exp_nat_mul,← exp_add]
      congr 1
      ring]
    rw [← pow_mul]
    change w < 1/2 at h₆
    nlinarith only [mul_lt_mul_of_pos_left h₆ (show 0 < w^4 by positivity)]
  intro y hy'
  have hp' := plateau high ha (ht.start n) h₁ h₂ h₃ (pow_pos hw 2)
    (mul_le_mul_of_nonneg_right hy'.1.le (ht.scale n).le)
    (add_le_add (mul_le_mul_of_nonneg_right hy'.2.le (ht.scale n).le) hw') (h₅.trans_lt hl)
  unfold angular response
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ?_ pi_pos.le) (ht.scale n).le) h₇
  apply Real.sqrt_le_iff.mpr
  refine ⟨hw.le,?_⟩
  rcases hp'.excludes (regular ha _ h₄).2 with h|h
  · nlinarith only [h,sq_nonneg (slope (tail ha (S n) 0 (N n)) (y*L n))]
  · nlinarith only [h,sq_nonneg (1-slope (tail ha (S n) 0 (N n)) (y*L n))]

assert_kernel_only SteadyAt.slow
end TetraStereo.Engine.RingSaddle.Profile.Block
