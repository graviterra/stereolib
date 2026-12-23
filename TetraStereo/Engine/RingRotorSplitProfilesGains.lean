import TetraStereo.Engine.RingRotorSplitProfilesClock
import TetraStereo.Engine.RingRotorSplitProfileNewCost

/-! # From local log-cost estimates to information ratios -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock

variable {K : ℕ → Curve} {L r C M : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {f : ℝ → ℝ} {z l h α v a b d : ℝ} {up : Bool}

variable {A : Finset ℝ} {u : ℝ → Bool} {δ ε : ℝ}


theorem ratio_error {x y E : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : y ≤ E)
    (he : |log x - log y| < min 1 (ε/(2*E))) : |x-y| < ε := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  have h₃ := (lt_div_iff₀ (mul_pos (show (0:ℝ)<2 by norm_num) (hy.trans_le hb))).mp h₂
  have h₄ := mul_le_mul_of_nonneg_right (Real.abs_exp_sub_one_le h₁.le) hy.le
  rw [Real.exp_sub,Real.exp_log hx,Real.exp_log hy] at h₄
  conv_lhs at h₄ => rhs; rw [← abs_of_pos hy]
  rw [← abs_mul] at h₄
  rw [sub_mul,div_mul_cancel₀ x hy.ne',one_mul] at h₄
  exact h₄.trans_lt ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_lt (by linarith))

def GainAt (K : Curve) (x T ε : ℝ) :=
  ∀ k : ℝ, 0 < k → |log k| ≤ T →
    |K (exp (-2*(x+log k))) / K (exp (-2*x)) - gain (ascending K x) k| < ε

theorem gain_bounds (up : Bool) {T k : ℝ} (hk : 0 < k) (ht : |log k| ≤ T) :
    0 < gain up k ∧ gain up k ≤ 2 + exp T ^ 2 := by
  have h := (Real.log_le_iff_le_exp hk).mp (abs_le.mp ht).2
  cases up <;> simp only [gain,Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> try positivity
  · apply le_trans (b := (2:ℝ))
    · rw [div_le_iff₀ (by positivity : 0 < 1+k^2)]
      linarith
    nlinarith
  nlinarith [pow_le_pow_left₀ hk.le h 2]

assert_kernel_only ratio_error
assert_kernel_only gain_bounds
end TetraStereo.Engine.RingSaddle.Profile.Block
