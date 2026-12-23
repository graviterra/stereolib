import TetraStereo.Engine.RingRotorSplitBiasNewROffset
import TetraStereo.Engine.RingRotorSplitLadderIntegral

/-! # Bounding the norm of a score increment by its disagreement angle -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)

theorem square_vector {f : Ω → ℝ} (h : MemLp f 2 μ) :
    ‖h.toLp f‖^2 = ∫ w, f w ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with w hw
  rw [hw,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem sum_vector {f : ℕ → Ω → ℝ} (h : ∀ i, MemLp (f i) 2 μ) (n : ℕ) :
    (∫ w, (∑ i ∈ Finset.range n, f i w)^2 ∂μ) ≤ (∑ i ∈ Finset.range n, ‖(h i).toLp (f i)‖)^2 := by
  let g (i : ℕ) := (h i).toLp (f i)
  have hn (j : ℕ) : ∀ᵐ w ∂μ, (∑ i ∈ Finset.range j, g i) w = ∑ i ∈ Finset.range j, f i w := by
    induction j with
    | zero => simp; exact Lp.coeFn_zero ℝ 2 μ
    | succ j ih =>
      filter_upwards [Lp.coeFn_add (∑ i ∈ Finset.range j, g i) (g j), ih, (h j).coeFn_toLp] with w hw hi hj
      rw [Finset.sum_range_succ,hw,Pi.add_apply,hi,Finset.sum_range_succ]
      exact congrArg (_ + ·) hj
  have he : (∫ w, (∑ i ∈ Finset.range n, f i w)^2 ∂μ) = ‖∑ i ∈ Finset.range n, g i‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hn n] with w hw
    rw [hw,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _

def gap (s t : ℝ) (w : Ω) := |E.Z t w - E.Z s w|

theorem gap_lp (s t : ℝ) : MemLp (E.gap s t) 2 μ :=
  ((E.unit_moments t).1.sub (E.unit_moments s).1).norm

theorem gap_angle [IsProbabilityMeasure μ] (s t : ℝ) :
    ‖(E.gap_lp s t).toLp _‖ ≤ π * E.odds s t := by
  have he : (∫ w, E.gap s t w ^ 2 ∂μ) = 2 - 2*E.covariance s t := by
    simp only [gap,sq_abs]
    simpa only [neg_one_mul,one_mul,sub_eq_neg_add] using
      (show (∫ w, (-1*E.Z s w + 1*E.Z t w)^2 ∂μ) = 2-2*E.covariance s t by
        rw [(E.pair_moments s t (-1) 1).2]; ring)
  rw [odds, E.velocity_opposite, mul_div_cancel₀ _ Real.pi_ne_zero]
  let θ := arccos (E.covariance s t) / 2
  have hθ : 0 ≤ θ := div_nonneg (arccos_nonneg _) (by norm_num)
  have hp : θ ≤ π := (half_le_self (arccos_nonneg _)).trans (arccos_le_pi _)
  have hc : cos (2*θ) = E.covariance s t := by
    unfold θ
    rw [mul_div_cancel₀ _ two_ne_zero,cos_arccos (E.covariance_abs s t).1 (E.covariance_abs s t).2]
  rw [cos_two_mul'] at hc
  have hq : ‖(E.gap_lp s t).toLp _‖ = 2*sin θ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num)
      (sin_nonneg_of_nonneg_of_le_pi hθ hp))).mp
    rw [square_vector,he]
    linarith only [hc,cos_sq_add_sin_sq θ]
  rw [hq]
  exact (mul_le_mul_of_nonneg_left (sin_le hθ) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (mul_div_cancel₀ _ two_ne_zero)

assert_kernel_only sum_vector
assert_kernel_only gap_angle
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
