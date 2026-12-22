import TetraStereo.Gaussian.Loss
import Mathlib.Tactic.Positivity

/-! Fixed sample test for unequal detector efficiencies. Both tail bounds
hold for arbitrary dependence on the prior sequence of wins and losses,
provided the corresponding conditional win bounds hold at every history. -/
noncomputable section
namespace GaussianNoise.Loss

def reject (p : List Bool → ℝ) : ℕ → List Bool → ℕ → ℝ
  | 0, _, w => if 1416 ≤ w then 1 else 0
  | n+1, h, w => p h * reject p n (true::h) (w+1) +
      (1 - p h) * reject p n (false::h) w

/-- Bound an affine function of the rejection probability by a product
whose conditional expected multiplier is at most one. -/
lemma certificate (p : List Bool → ℝ) (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (step : ∀ h, 0 ≤ p h ∧ p h ≤ 1 ∧ p h * a + (1-p h) * b ≤ 1)
    (endpt : ∀ w l : ℕ, w+l = 1500 →
      c + d * (if 1416 ≤ w then 1 else 0) ≤ a^w * b^l)
    (n : ℕ) (h : List Bool) (w l : ℕ) (tot : n+w+l = 1500) :
    c + d * reject p n h w ≤ a^w * b^l := by
  induction n generalizing h w l with
  | zero => rw [reject]; exact endpt w l (by omega)
  | succ n ih =>
    obtain ⟨hp,hq,hs⟩ := step h
    have h₁ := mul_le_mul_of_nonneg_left (ih (true::h) (w+1) l (by omega)) hp
    have h₂ := mul_le_mul_of_nonneg_left (ih (false::h) w (l+1) (by omega)) (sub_nonneg.mpr hq)
    have h₃ := mul_le_mul_of_nonneg_right hs (show 0 ≤ a^w * b^l by positivity)
    rw [pow_succ] at h₁ h₂
    rw [reject]
    linarith only [h₁,h₂,h₃]

theorem false_rejection (p : List Bool → ℝ)
    (hp : ∀ h, 0 ≤ p h ∧ p h ≤ 8/9 + 1/60) :
    reject p 1500 [] 0 ≤ 1/1000000 := by
  have above : 1000000 ≤ (171/163 : ℝ)^1416 * (9/17 : ℝ)^84 := by
    rw [show 1416 = 118 * 12 by rfl, show 84 = 7 * 12 by rfl, pow_mul, pow_mul, ← mul_pow]
    exact le_trans (by norm_num : (1000000 : ℝ) ≤ (16/5)^12)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have ht : ∀ w l : ℕ, w+l = 1500 →
      0 + 1000000 * (if 1416 ≤ w then 1 else 0) ≤ (171/163 : ℝ)^w * (9/17 : ℝ)^l := by
    intro w l hw
    split
    · rename_i high
      rw [zero_add, mul_one]
      exact above.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) high)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show l ≤ 84 by omega))
        (by positivity) (by positivity))
    · rw [mul_zero, zero_add]; positivity
  have h := certificate p _ _ _ _ (by norm_num) (by norm_num)
    (fun u => ⟨(hp u).1, by linarith [(hp u).2], by linarith [(hp u).2]⟩)
    ht 1500 [] 0 0 rfl
  rw [pow_zero, pow_zero] at h
  linarith only [h]

/-- A power guarantee for a conditional win rate at least the ideal
two-copy prediction, without an independence assumption across trials. -/
theorem power (p : List Bool → ℝ)
    (hp : ∀ h, Game.win 1 ((1/4)^2) ≤ p h ∧ p h ≤ 1) :
    39/40 ≤ reject p 1500 [] 0 := by
  have below : 40 ≤ (68/69 : ℝ)^1415 * (4/3 : ℝ)^85 := by
    rw [show 1415 = 283 * 5 by rfl, show 85 = 17 * 5 by rfl, pow_mul, pow_mul, ← mul_pow]
    exact le_trans (by norm_num : (40 : ℝ) ≤ (21/10)^5)
      (pow_le_pow_left₀ (by norm_num) (by rw [show 283 = 140 + 143 by rfl, pow_add]; norm_num) _)
  have ht : ∀ w l : ℕ, w+l = 1500 →
      40 + (-40) * (if 1416 ≤ w then 1 else 0) ≤ (68/69 : ℝ)^w * (4/3 : ℝ)^l := by
    intro w l hw
    split
    · rw [mul_one, add_neg_cancel]; positivity
    · rw [mul_zero, add_zero]
      exact below.trans (mul_le_mul
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show w ≤ 1415 by omega))
        (pow_le_pow_right₀ (by norm_num) (show 85 ≤ l by omega)) (by positivity) (by positivity))
  have h := certificate p _ _ _ _ (by norm_num) (by norm_num)
    (fun u => ⟨by linarith [(hp u).1, Game.product_game.2.1], (hp u).2,
      by linarith [(hp u).1, Game.product_game.2.1]⟩) ht 1500 [] 0 0 rfl
  rw [pow_zero, pow_zero] at h
  linarith only [h]

#print axioms certificate
#print axioms false_rejection
#print axioms power
end GaussianNoise.Loss
