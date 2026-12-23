import TetraStereo.Engine.RingRotorSplitWidthMoments
import TetraStereo.Engine.RingRotorSplitExitIID
import TetraStereo.Engine.RingRotorSplitExitMeet

/-! # Stopping at either side of a block, with a uniform second-moment estimate -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

omit [IsProbabilityMeasure μ] in
theorem clock_shift (H : Clock μ X K v) (j : ℕ) :
    Clock μ (fun k => X (j+k)) K v :=
  ⟨fun _ => H.measurable _, H.independent.precomp (g := fun k => j+k)
    (fun _ _ he => Nat.add_left_cancel he), fun _ => H.bounded _,fun _ => H.centered _,
    fun _ => H.spread _,H.nondegenerate,H.nonneg⟩

theorem WalkLaw.clock (H : WalkLaw μ X K) : Clock μ X K (variance (X 0) μ) :=
  of_iid H.meas H.independent H.same H.support H.center H.positive

theorem stopped_square (H : Clock μ X K v) (hh : h ∈ Icc (0:ℝ) L) (n : ℕ) :
    (∫ ω, (stopped X L h n ω)^2 ∂μ) ≤ n*K^2 := by
  induction n with
  | zero => simp [stopped,frozen]
  | succ n ih =>
    have hl : (∫ ω, live L h (stopped X L h n ω) ∂μ) ≤ 1 := by
      have hle : (∫ ω, live L h (stopped X L h n ω) ∂μ) ≤ ∫ _ : Ω, (1:ℝ) ∂μ := by
        refine integral_mono (live_int _ _ (stopped_measurable H.measurable ..))
          (integrable_const _) ?_
        intro ω
        rcases live_cases L h (stopped X L h n ω) with ⟨_,he⟩ | ⟨_,he⟩ <;> simp [he]
      simpa using hle
    have hs : (∫ ω, X n ω ^2 ∂μ) ≤ K^2 := by
      have hle : (∫ ω, X n ω ^2 ∂μ) ≤ ∫ _ : Ω, K^2 ∂μ := by
        refine integral_mono_ae (bounded_integrable (H.measurable n)
          (H.bounded n)).2 (integrable_const _) ?_
        filter_upwards [H.bounded n] with ω hw
        exact sq_le_sq.mpr (hw.trans (le_abs_self _))
      simpa using hle
    rw [H.square_step hh]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hl (integral_nonneg (μ := μ)
      (fun ω => sq_nonneg (X n ω)))]

theorem quartic_step {a b : ℝ} (hb : |b| ≤ K) :
    (a+b)^4 ≤ a^4 + 4*a^3*b + 8*K^2*a^2 + 3*K^4 := by
  have hs := sq_le_sq.mpr (hb.trans (le_abs_self K))
  have h4 := pow_le_pow_left₀ (sq_nonneg _) hs 2
  nlinarith only [h4, mul_le_mul_of_nonneg_right hs (sq_nonneg a),sq_nonneg (a*b-b^2)]

assert_kernel_only stopped_square
assert_kernel_only quartic_step
end TetraStereo.Engine.RingSaddle.Width
