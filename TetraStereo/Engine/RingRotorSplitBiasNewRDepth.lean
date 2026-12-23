import TetraStereo.Engine.RingRotorSplitBiasNewRUniform

/-! # A deterministic gap for every incorrect rotation offset -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
open TetraStereo.Engine.RingSaddle.Profile (Matches model energy)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {l s t r B c m ε : ℝ} {up : Bool} (E : ScoreCurve μ)


def depth (ε m : ℝ) := (exp ε - 1) * m / (exp ε + 1)

theorem depth_pos (he : 0 < ε) (hm : 0 < m) : 0 < depth ε m :=
  div_pos (mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr he)) hm) (by positivity)

private theorem separation {a b : ℝ} (he : 0 < ε) (hm : 0 < m)
    (h : m ≤ |a| + |b|) (hd : |a+b| < depth ε m) :
    a*b < 0 ∧ |b| < exp ε * |a| ∧ |a| < exp ε * |b| := by
  have h₀ := (lt_div_iff₀ (show 0 < exp ε+1 by positivity)).mp hd
  have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (Real.one_lt_exp_iff.mpr he).le)
  have h₂ : |a+b| < m := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ exp ε+1 by positivity)
    linarith only [h₀,hm]
  refine ⟨?_,?_,?_⟩
  · by_contra! hs
    have heq : |a| * |b| = a*b := by rw [← abs_mul, abs_of_nonneg hs]
    have hu := pow_lt_pow_left₀ (h₂.trans_le h) (abs_nonneg (a+b)) (by decide : (2:ℕ) ≠ 0)
    linarith only [hu,heq,sq_abs (a+b),sq_abs a,sq_abs b]
  · have h₃ : |b| ≤ |a+b| + |a| := by
      simpa using abs_sub (a+b) a
    linarith only [h₀,h₁,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ exp ε+1 by positivity)]
  have h₃ : |a| ≤ |a+b| + |b| := by simpa using abs_sub (a+b) b
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ exp ε+1 by positivity)]

theorem rotation_depth {a b x : ℝ} (he : 0 < ε) (hm : 0 < m) (ha : m ≤ |a|) (hb : m ≤ |b|)
    (hd : |leftWeight x*a + rightWeight x*b| < depth ε m) :
    a*b < 0 ∧ |x - log (|a/b|)| < ε := by
  have h₀ := hm.trans_le ha
  have h₁ := hm.trans_le hb
  have h₂ : 0 < leftWeight x := one_div_pos.mpr (sqrt_pos.mpr (Profile.rise_pos x))
  have h₃ : 0 < rightWeight x := div_pos (exp_pos _) (sqrt_pos.mpr (Profile.rise_pos x))
  have hu : 1 ≤ leftWeight x + rightWeight x := by
    nlinarith [weight_unit x,mul_nonneg h₂.le h₃.le]
  have hs : m ≤ |leftWeight x*a| + |rightWeight x*b| := by
    rw [abs_mul,abs_mul,abs_of_pos h₂,abs_of_pos h₃]
    linarith only [mul_le_mul_of_nonneg_left ha h₂.le,mul_le_mul_of_nonneg_left hb h₃.le,
      mul_le_mul_of_nonneg_right hu hm.le]
  obtain ⟨hh,hl,hr⟩ := separation he hm hs hd
  rw [abs_mul,abs_mul,abs_of_pos h₂,abs_of_pos h₃] at hl hr
  have hrw : rightWeight x = exp x * leftWeight x := by
    unfold rightWeight leftWeight
    ring
  refine ⟨?_,?_⟩
  · by_contra! hs'
    exact hh.not_ge (by
      rw [show leftWeight x*a*(rightWeight x*b) = leftWeight x*rightWeight x*(a*b) by ring]
      exact mul_nonneg (mul_pos h₂ h₃).le hs')
  rw [abs_div,Real.log_div h₀.ne' h₁.ne',abs_lt]
  constructor
  · rw [hrw] at hr
    have hu := (mul_lt_mul_iff_right₀ h₂).mp
      (show leftWeight x * |a| < leftWeight x * (exp ε * exp x * |b|) by linarith only [hr])
    have hl : log |a| < ε + x + log |b| := by
      rw [← exp_lt_exp, exp_add, exp_add,exp_log h₀,exp_log h₁]
      exact hu
    linarith
  rw [hrw] at hl
  have hu := (mul_lt_mul_iff_right₀ h₂).mp
    (show leftWeight x * (exp x * |b|) < leftWeight x * (exp ε * |a|) by linarith only [hl])
  have hh : x + log |b| < ε + log |a| := by
    rw [← exp_lt_exp,exp_add,exp_add,exp_log h₀,exp_log h₁]
    exact hu
  linarith

assert_kernel_only depth_pos
assert_kernel_only rotation_depth
end TetraStereo.Engine.RingSaddle.Spectral.ScoreCurve
