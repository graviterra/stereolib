import TetraStereo.Engine.RingRotorSplitBiasNewClockAtom

import TetraStereo.Engine.RingRotorSplitFisher

/-! # Exact drift matching and a quadratic bound on the comparison cost -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open BrownianPath
variable {a t : ℝ} {ω : BrownianPath}

def tuned (u : ℝ) := log ((1+u)/(1-u))/2

theorem tuned_bounds {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    exp (2*tuned u) = (1+u)/(1-u) ∧ u ≤ tuned u ∧ tuned u - u ≤ u^2*tuned u := by
  have hp := sub_pos.mpr hu.2
  have hq : 1 < (1+u)/(1-u) := (lt_div_iff₀ hp).mpr (by linarith [hu.1])
  let x := tuned u
  have hx : 0 < x := half_pos (log_pos hq)
  have he : exp (2*x) = (1+u)/(1-u) := by
    unfold x tuned
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log (one_pos.trans hq)]
  have ht : sinh x = u*cosh x := by
    have h₁ := congrArg (fun z => z * exp (-x)) ((eq_div_iff hp.ne').mp he)
    dsimp only at h₁
    rw [mul_right_comm (exp (2*x)),← exp_add,show 2*x + -x = x by ring] at h₁
    rw [sinh_eq,cosh_eq]
    linarith
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos x
  have h₂ := Fisher.xc_ge hx
  rw [Fisher.c,← mul_div_assoc,le_div_iff₀ hs,one_mul,ht] at h₂
  refine ⟨he,(mul_le_mul_iff_left₀ hc).mp h₂,?_⟩
  change x-u ≤ u^2*x
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  have hr : x ≤ sinh x * cosh x := (self_le_sinh_iff.mpr hx.le).trans
    (le_mul_of_one_le_right hs.le (one_le_cosh x))
  have hh := cosh_sq_sub_sinh_sq x
  rw [ht] at hr hh
  linarith only [hr,congrArg (fun z => z*x) hh]

def matched (L δ : ℝ) := L*tuned (δ/L)

theorem matched_bounds {L δ : ℝ} (hδ : δ ∈ Icc (1:ℝ) 2) (hL : 2 < L) :
    δ/L ∈ Ioo (0:ℝ) 1 ∧ exp (2*matched L δ*(1/L)) = (1+δ/L)/(1-δ/L) ∧
      δ ≤ matched L δ ∧ (matched L δ - δ)/matched L δ ≤ 4/L^2 := by
  have hp := one_pos.trans_le hδ.1
  have hl := (show (0:ℝ) < 2 by norm_num).trans hL
  have hu : δ/L ∈ Ioo (0:ℝ) 1 := ⟨by positivity,(div_lt_one hl).mpr (hδ.2.trans_lt hL)⟩
  obtain ⟨he,hh,hb⟩ := tuned_bounds hu
  have hm : δ ≤ matched L δ := by
    rw [matched,mul_comm]
    exact (div_le_iff₀ hl).mp hh
  refine ⟨hu,?_,hm,?_⟩
  · rw [show 2*matched L δ*(1/L) = 2*tuned (δ/L) by unfold matched; field_simp,he]
  refine le_trans (b := (δ/L)^2) ?_ ?_
  · rw [div_le_iff₀ (hp.trans_le hm)]
    unfold matched
    have h := mul_le_mul_of_nonneg_left hb hl.le
    rw [mul_sub,mul_div_cancel₀ _ hl.ne'] at h
    linarith
  rw [div_pow]
  exact div_le_div_of_nonneg_right (by nlinarith [hδ.2]) (sq_nonneg _)

assert_kernel_only matched_bounds
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
