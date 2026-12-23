import TetraStereo.Engine.RingRotorSplitDonskerSquare

/-! # A fourth-moment bound uniform in the two stopping thresholds -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

theorem stop_power (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L) (n p : ℕ) :
    Integrable (fun ω => stopped X L h n ω ^ p) μ := by
  refine Integrable.of_bound ((stopped_measurable H.measurable L h n).pow_const p).aestronglyMeasurable
    ((L+K)^p) ?_
  filter_upwards [H.norm_bound hh n] with ω hw
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hw p

theorem stop_four_step (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L) (n : ℕ) :
    (∫ ω, stopped X L h (n+1) ω ^ 4 ∂μ) ≤
      (∫ ω, stopped X L h n ω ^ 4 ∂μ) + 8*K^2*(∫ ω, stopped X L h n ω ^ 2 ∂μ) + 3*K^4 := by
  let S := stopped X L h n
  let a := fun y : ℝ => 4*y^3*live L h y
  have hm := stopped_measurable H.measurable L h n
  have ha : Measurable a := (measurable_const.mul (measurable_id.pow_const _)).mul (live_measurable L h)
  have hi : Integrable (fun ω => a (S ω)) μ := by
    refine Integrable.of_bound (ha.comp hm).aestronglyMeasurable (4*(L+K)^3) ?_
    filter_upwards [H.norm_bound hh n] with ω hw
    change ‖4*S ω^3*live L h (S ω)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4)]
    rcases live_cases L h (S ω) with ⟨_,he⟩|⟨_,he⟩
    · rw [he,abs_one,mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw _) (by norm_num)
    · rw [he,abs_zero,mul_zero]
      exact mul_nonneg (by norm_num) (pow_nonneg ((abs_nonneg _).trans hw) _)
  have hj := (bounded_integrable (H.measurable n) (H.bounded n)).1
  have hind := (H.indep L h n).comp ha measurable_id
  have hp : Integrable (fun ω => a (S ω) * X n ω) μ := hind.integrable_mul hi hj
  have h4 := stop_power H hh n 4
  have h2 := (stop_power H hh n 2).const_mul (8*K^2)
  have hsum : Integrable (fun ω => S ω^4 + a (S ω)*X n ω) μ := h4.add hp
  have hb : Integrable (fun ω => S ω^4 + a (S ω)*X n ω + 8*K^2*S ω^2) μ := hsum.add h2
  have hzero : (∫ ω, a (S ω) * X n ω ∂μ) = 0 :=
    (hind.integral_fun_mul_eq_mul_integral hi.1 hj.1).trans (by simp [H.centered])
  have hu : (∫ ω, stopped X L h (n+1) ω ^ 4 ∂μ) ≤
      ∫ ω, S ω^4 + a (S ω) * X n ω + 8*K^2*S ω^2 + 3*K^4 ∂μ := by
    refine integral_mono_ae (stop_power H hh _ _) (hb.add (integrable_const _)) ?_
    filter_upwards [H.bounded n] with ω hw
    change (S ω + live L h (S ω) * X n ω)^4 ≤ _
    have hb' : |live L h (S ω) * X n ω| ≤ K := by
      rcases live_cases L h (S ω) with ⟨_,he⟩|⟨_,he⟩
      · simpa [he] using hw
      · simpa [he] using H.nonneg
    apply (quartic_step (a := S ω) hb').trans_eq
    unfold a
    ring
  rw [integral_add hb (integrable_const _),integral_add hsum h2,
    integral_add h4 hp,hzero,add_zero,integral_const_mul,integral_const,probReal_univ,one_smul] at hu
  exact hu

theorem stopped_fourth (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L) (n : ℕ) :
    (∫ ω, stopped X L h n ω ^ 4 ∂μ) ≤ 4*n^2*K^4 := by
  induction n with
  | zero => simp [stopped,frozen]
  | succ n ih =>
    refine (stop_four_step H hh n).trans ?_
    push_cast
    linarith only [ih,mul_le_mul_of_nonneg_left (stopped_square H hh n) (sq_nonneg K),
      show 0 ≤ K^4 by positivity]

assert_kernel_only stopped_fourth
end TetraStereo.Engine.RingSaddle.Width
