import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite history tree, allowing dependence on the entire previous
win/loss sequence. The rejection rule is fixed in advance. -/
noncomputable section
namespace GaussianNoise.Shots

def reject (p : List Bool → ℝ) : ℕ → List Bool → ℕ → ℝ
  | 0, _, w => if 375 ≤ w then 1 else 0
  | n+1, h, w => p h * reject p n (true::h) (w+1) +
      (1 - p h) * reject p n (false::h) w

def wealth (w l : ℕ) : ℝ := (19/17 : ℝ)^w * (1/3 : ℝ)^l

lemma above {w l : ℕ} (hw : 375 ≤ w) (hl : l ≤ 25) :
    1000000 ≤ wealth w l := by
  have h : 1000000 ≤ (19/17 : ℝ)^375 * (1/3 : ℝ)^25 := by
    rw [show 375 = 15 * 25 by rfl, pow_mul, ← mul_pow]
    exact le_trans (by norm_num : (1000000 : ℝ) ≤ (7/4)^25)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) 
  exact h.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hw)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl) (by positivity) (by positivity))

lemma bound (p : List Bool → ℝ) (hp : ∀ h, 0 ≤ p h ∧ p h ≤ 17/20)
    (n : ℕ) (h : List Bool) (w l : ℕ) (tot : n+w+l = 400) :
    reject p n h w ≤ wealth w l / 1000000 := by
  induction n generalizing h w l with
  | zero =>
    rw [reject]
    split
    · rename_i hw
      linarith [above (l := l) hw (by omega)]
    · unfold wealth; positivity
  | succ n ih =>
    obtain ⟨hp0,hp1⟩ := hp h
    rw [reject]
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (ih (true::h) (w+1) l (by omega)) hp0)
      (mul_le_mul_of_nonneg_left (ih (false::h) w (l+1) (by omega))
        (by linarith : 0 ≤ 1 - p h))).trans ?_
    have ht : 0 ≤ wealth w l := by unfold wealth; positivity
    have he := mul_le_mul_of_nonneg_right hp1 ht
    unfold wealth at he ⊢
    rw [pow_succ, pow_succ]
    linarith

theorem false_rejection (p : List Bool → ℝ)
    (hp : ∀ h, 0 ≤ p h ∧ p h ≤ 5/6 + 1/60) :
    reject p 400 [] 0 ≤ 1 / 1000000 := by
  have h := bound p (fun u => ⟨(hp u).1, by linarith [(hp u).2]⟩) 400 [] 0 0 rfl
  simpa only [wealth, pow_zero, one_mul] using h

#print axioms above
#print axioms bound
#print axioms false_rejection
end GaussianNoise.Shots
