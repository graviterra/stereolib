import TetraStereo.Engine.RingRotorSplitMatrixPast

/-! # An elementary predictable martingale estimate for a geometric sign filter -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : ℕ → Ω → ℝ} {l : ℝ}

namespace Signs

structure Stake (H : Signs μ R l) where
  w : ℕ → Ω → ℝ
  pred : ∀ n, Measurable[H.past n] (w n)
  b : ℕ → ℝ
  bound : ∀ n x, |w n x * (R n x - l)| ≤ b n
  finite : Summable (fun n => b n^2)

namespace Stake
variable {H : Signs μ R l} (A : Stake H)

def step (n : ℕ) (x : Ω) := A.w n x * (R n x - l)
def total (n : ℕ) (x : Ω) := ∑ i ∈ range n, A.step i x

omit [IsProbabilityMeasure μ] in
lemma next (n : ℕ) : A.total (n+1) = fun x => A.total n x + A.step n x := by
  funext x
  rw [total,total,sum_range_succ]

omit [IsProbabilityMeasure μ] in
lemma step_meas (n : ℕ) : Measurable[H.past (n+1)] (A.step n) :=
  ((A.pred n).mono (H.past.mono (Nat.le_succ n)) le_rfl).mul ((H.current n).sub measurable_const)

omit [IsProbabilityMeasure μ] in
lemma adapted (n : ℕ) : Measurable[H.past n] (A.total n) := by
  induction n with
  | zero => rw [show A.total 0 = fun _ => 0 by funext x; simp [total]]; exact measurable_const
  | succ n ih =>
    rw [A.next]
    exact (ih.mono (H.past.mono (Nat.le_succ n)) le_rfl).add (A.step_meas n)

lemma lp_step (n : ℕ) : MemLp (A.step n) 2 μ :=
  MemLp.of_bound ((A.step_meas n).mono (H.past.le _) le_rfl).aestronglyMeasurable (A.b n)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact A.bound n x)

lemma lp (n : ℕ) : MemLp (A.total n) 2 μ := by
  induction n with
  | zero => rw [show A.total 0 = fun _ => 0 by funext x; simp [total]]; exact memLp_const _
  | succ n ih =>
    rw [A.next]
    exact ih.add (A.lp_step n)

theorem fair : Martingale A.total H.past μ := by
  refine martingale_of_setIntegral_eq_succ (fun n => (A.adapted n).stronglyMeasurable)
    (fun n => (A.lp n).integrable (by norm_num)) fun n s hs => ?_
  rw [A.next,integral_add ((A.lp n).integrable (by norm_num)).integrableOn
    ((A.lp_step n).integrable (by norm_num)).integrableOn]
  have he : (∫ x in s, A.step n x ∂μ) = 0 := H.cancel_on n (A.pred n) hs
  rw [he,add_zero]

theorem square (n : ℕ) :
    (∫ x, A.total n x^2 ∂μ) ≤ ∑ j ∈ range n, A.b j^2 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have he : (∫ x, A.total n x*A.step n x ∂μ) = 0 := by
      simp only [step,← mul_assoc]
      exact H.cancel n ((A.adapted n).mul (A.pred n))
    have h₁ := (A.lp n).integrable_sq
    have h₂ := (A.lp_step n).integrable_sq
    have h₃ : Integrable (fun x => 2 * (A.total n x * A.step n x)) μ := ((A.lp n).integrable_mul (A.lp_step n)).const_mul 2
    have hh : (∫ x, A.step n x^2 ∂μ) ≤ A.b n^2 := by
      have hi := integral_mono h₂ (integrable_const (A.b n^2)) (fun x => by
        rw [← sq_abs (A.step n x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (A.bound n x) 2)
      simpa using hi
    rw [A.next,sum_range_succ]
    have hp (x : Ω) : (A.total n x + A.step n x)^2 =
        A.total n x^2 + 2 * (A.total n x*A.step n x) + A.step n x^2 := by ring
    simp_rw [hp]
    have h₄ : Integrable (fun x => A.total n x^2 + 2 * (A.total n x * A.step n x)) μ := h₁.add h₃
    rw [integral_add h₄ h₂,integral_add h₁ h₃,integral_const_mul,he]
    linarith

theorem convergence : ∀ᵐ x ∂μ, ∃ c, Tendsto (fun n => A.total n x) atTop (𝓝 c) := by
  let B := 1 + ∑' n, A.b n^2
  have hp : 0 ≤ B := by unfold B; positivity
  refine A.fair.submartingale.exists_ae_tendsto_of_bdd (R := ⟨B,hp⟩) fun n => ?_
  have hi := (A.lp n).integrable (by norm_num)
  rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm hi]
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  have h₂ := (A.lp n).integrable_sq
  refine (integral_mono hi.norm ((integrable_const (1:ℝ)).add h₂ : Integrable (fun x => 1+A.total n x^2) μ)
    (fun x => ?_)).trans ?_
  · change ‖A.total n x‖ ≤ 1 + A.total n x^2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (A.total n x+1)],
      by nlinarith [sq_nonneg (A.total n x-1)]⟩
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) h₂,integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl ((A.square n).trans
      (A.finite.sum_le_tsum _ (fun _ _ => sq_nonneg _)))

assert_kernel_only fair
assert_kernel_only square
assert_kernel_only convergence
end Stake
end Signs
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
