import TetraStereo.Engine.RingRotorSplitWidthDecay

/-! # The sharp stretched exponential cutoff for one side of a random walk -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {K c : ℝ}

theorem WalkLaw.fast (h : WalkLaw μ X K) (hK : 0 < K) {γ : ℝ}
    (hγ : 1/2 < γ) (hc : 0 < c) :
    ∀ᵐ ω ∂μ, Summable fun n => exp (walk X n ω - c*(n:ℝ)^γ) := by
  let d := c/2
  have hd : 0 < d := half_pos hc
  have ht : 0 < (coefficient K : ℝ) := by
    unfold coefficient
    push_cast
    rw [Real.norm_eq_abs,abs_of_pos (by linarith : 0 < K - -K)]
    have : 0 < K - -K := by linarith
    positivity
  let E := fun n : ℕ => {ω | d*(n:ℝ)^γ ≤ walk X n ω}
  have hs : Summable (fun n => μ.real (E n)) := by
    apply (decay (show 0 < d^2/(2*(coefficient K:ℝ)) by positivity)
      (show 0 < γ+γ-1 by linarith)).of_norm_bounded_eventually_nat
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by positivity
    have hb := (h.subG n).measure_ge_le (ε := d*(n:ℝ)^γ) (by positivity)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    apply hb.trans_eq
    congr 1
    push_cast
    rw [rpow_sub_one hn'.ne',rpow_add hn',mul_pow,sq ((n:ℝ)^γ)]
    ring
  filter_upwards [eventual_upper hs] with ω hω
  apply (decay hd (by linarith : 0 < γ)).of_norm_bounded_eventually_nat
  filter_upwards [hω] with n hn
  have hu : walk X n ω < d*(n:ℝ)^γ := lt_of_not_ge hn
  rw [Real.norm_of_nonneg (exp_pos _).le]
  apply exp_le_exp.mpr
  unfold d at *
  linarith

theorem WalkLaw.slow (h : WalkLaw μ X K) {γ : ℝ} (hγ : γ ≤ 1/2) (hc : 0 < c) :
    ∀ᵐ ω ∂μ, ¬ Summable fun n => exp (walk X n ω - c*(n:ℝ)^γ) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (h.crosses c)] with ω hw hs
  apply hw
  refine ⟨0,?_⟩
  filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 1] with n hn hn'
  have hle : (n:ℝ)^γ ≤ √n := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') hγ
  have hneg := exp_lt_one_iff.mp hn
  linarith [mul_le_mul_of_nonneg_left hle hc.le]

assert_kernel_only WalkLaw.fast
assert_kernel_only WalkLaw.slow
end TetraStereo.Engine.RingSaddle.Width
