import TetraStereo.Engine.RingRotorSplitPoissonBiasLayer

/-!
# Exact two-sign risk of the terminal range experiment

By the opposite-tilt identity the two one-sided errors are equal,
with the closed value in the timing-bias formula. The comparison allows
randomized tests on the original sample space.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
namespace TetraStereo.Engine.RingSaddle.Wiener
open SplitTime

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {c k : ℝ} {ω : Ω}

omit m in
private theorem opposite_value (hc : 0 < c) (hp : Extrema.Path (track B ω)) (k : ℝ) :
    oppositeWeight B k c ω = (finishUp B c).indicator (terminal B (-k) c) ω +
      exp (-(2*k*c)) * (finishUp B c)ᶜ.indicator (terminal B (-k) c) ω := by
  have he : B (time B c ω) ω =
      topAt B c ω - c * (1-Extrema.mark (track B ω) c) := hp.endpoint hc
  rcases Extrema.mark_cases (track B ω) c with hm|hm
  · simp only [oppositeWeight,indicator,finishUp,terminal,weight,mem_setOf_eq,
      mem_compl_iff,hm,zero_ne_one,if_false,not_false_eq_true,if_true,zero_add,← exp_add,he]
    congr 1
    ring
  · simp [oppositeWeight,indicator,finishUp,terminal,weight,hm,← exp_add,he]
    ring

private theorem solve_opposite {u v t : ℝ} (ht : t ≠ 0) (hn : u+v = 1)
    (he : u + exp (-t)*v = t/(exp t - 1)) :
    u = signError t := by
  have hp : exp t - 1 ≠ 0 := sub_ne_zero.mpr (by rwa [Ne,exp_eq_one_iff])
  have h := congrArg (fun a => a * exp t) ((eq_div_iff hp).mp he)
  dsimp only at h
  rw [mul_right_comm,add_mul,mul_right_comm (exp (-t)),← exp_add,neg_add_cancel,exp_zero,
    one_mul] at h
  rw [signError,eq_div_iff (pow_ne_zero _ hp)]
  linear_combination h - (exp t - 1)*hn

theorem signError_reflect {t : ℝ} (ht : t ≠ 0) : signError (-t) = 1 - signError t := by
  have hp : exp t - 1 ≠ 0 := sub_ne_zero.mpr (by rwa [Ne,exp_eq_one_iff])
  have hn : exp (-t) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by rw [Ne,exp_eq_one_iff]; exact neg_ne_zero.mpr ht)
  rw [signError,signError,div_eq_iff (pow_ne_zero _ hn)]
  rw [exp_neg]
  field_simp
  ring

variable [IsProbabilityMeasure μ]

theorem Process.tilt_up_negative (P : Process μ ℱ B) (hc : 0 < c) (hk : k ≠ 0) :
    (stoppedTilt B (-k) c μ).real (finishUp B c) = signError (2*k*c) := by
  have hi := P.term_int hc.le (-k)
  have hm := P.up_meas c
  have h := (P.opposite_transform hc hk).2
  rw [integral_congr_ae (P.path.mono fun _ hp => opposite_value hc hp k),
    integral_add (hi.indicator hm) ((hi.indicator hm.compl).const_mul _),
    integral_const_mul,integral_indicator hm,integral_indicator hm.compl] at h
  rw [P.tilt_real hc.le]
  exact solve_opposite (mul_ne_zero (mul_ne_zero two_ne_zero hk) hc.ne')
    ((integral_add_compl hm hi).trans (P.term_mean hc.le _)) h

theorem Process.tilt_down (P : Process μ ℱ B) (hc : 0 < c) (hk : k ≠ 0) :
    (stoppedTilt B k c μ).real (finishUp B c)ᶜ = signError (2*k*c) := by
  have hh := P.tilt_up_negative hc (neg_ne_zero.mpr hk)
  rw [neg_neg,mul_neg,neg_mul,signError_reflect (mul_ne_zero (mul_ne_zero two_ne_zero hk)
    hc.ne')] at hh
  letI := P.tilt_probability hc.le k
  have hm := measureReal_add_measureReal_compl (μ := stoppedTilt B k c μ) (P.up_meas c)
  rw [probReal_univ] at hm
  linarith

theorem Process.sign_decision (P : Process μ ℱ B) (hc : 0 < c) (hk : 0 < k) :
    let R := signRisk (stoppedTilt B k c μ) (stoppedTilt B (-k) c μ)
    R ((finishUp B c).indicator 1) = signError (2*k*c) ∧
      ∀ p : Ω → ℝ, Measurable p → (∀ ω, p ω ∈ Icc (0:ℝ) 1) →
        signError (2*k*c) ≤ R p := by
  intro R
  have he : R ((finishUp B c).indicator 1) = signError (2*k*c) :=
    (reflected_risk (P.up_meas c)
      ((P.tilt_down hc hk.ne').trans (P.tilt_up_negative hc hk.ne').symm)).trans
      (P.tilt_down hc hk.ne')
  exact ⟨he,fun _ hp hb => he.symm.trans_le (P.tilt_optimal hc hk hp hb)⟩

assert_kernel_only Process.sign_decision
end TetraStereo.Engine.RingSaddle.Wiener
end
