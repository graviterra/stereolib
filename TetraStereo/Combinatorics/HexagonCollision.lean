import Mathlib.Tactic.LinearCombination
import TetraStereo.Combinatorics.HexagonWords
import TetraStereo.Combinatorics.HexagonStrip

/-!
# A forced coincidence in the rail

Successive basis vectors satisfy 3d(n+2) − 2d(n+1) + 3d(n) = 0.
This transports the two actual initial rail steps without choosing a plane,
a projection or a starting pose. Groups of two steps can then be summed
over six constant blocks. The cancellation uses only real module laws.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

def ray (p q : V) : ℕ → V
  | 0 => p
  | 1 => q
  | i+2 => (2/3 : ℝ) • ray p q (i+1) - ray p q i

theorem ray_step (p q : V) {i j k : ℕ} (h : i+1=j ∨ j+1=i) (h' : j+1=k ∨ k+1=j) :
    ray p q k = if decide (i < j) = decide (j < k)
      then (2/3 : ℝ) • ray p q j - ray p q i else ray p q i := by
  rcases h with h | h <;> rcases h' with h' | h'
  · rw [if_pos (decide_eq_decide.mpr (by omega)), ← h', ← h]
    rw [ray]
  · rw [if_neg (by simp only [decide_eq_decide]; omega), show k = i by omega]
  · rw [if_neg (by simp only [decide_eq_decide]; omega), show k = i by omega]
  · rw [if_pos (decide_eq_decide.mpr (by omega)), ← h, ← h', ray]
    module

/-- Transfer from a recurrence, which will be derived from the 3D strip. -/
theorem forced_steps {A : ℕ → V} {m : ℕ} (hm : 0 < m)
    (hr : ∀ i, i+2 < 12*m → step A (i+2) =
      if target m i = target m (i+1) then (2/3 : ℝ) • step A (i+1) - step A i else step A i)
    (i : ℕ) (hi : i < 12*m) :
    step A i = ray (step A 0) (step A 1) (expo m i) := by
  induction i using Nat.twoStepInduction with
  | zero =>
    rw [show expo m 0 = 0 by simp [expo,hm], ray]
  | one =>
    rw [show expo m 1 = 1 by simp [expo,show 1 < 4*m by omega], ray]
  | more i h₀ h₁ =>
    rw [hr i hi, h₀ (by omega), h₁ (by omega)]
    exact (ray_step _ _ (expo_adjacent (m:=m) (i:=i)) (expo_adjacent (m:=m) (i:=i+1))).symm

/-- Summing a constant two-step increment, allowing a partial block. -/
theorem pair_run (A : ℕ → V) (u : V) (b n : ℕ)
    (h : ∀ j, b ≤ j → j < b+n → step A (2*j) + step A (2*j+1) = u) :
    A (2*(b+n)) - A (2*b) = (n:ℝ) • u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := h (b+n) (by omega) (by omega)
    have prev := ih fun j hb hj => h j hb (by omega)
    unfold step at he
    rw [show 2 * (b + (n+1)) = 2*(b+n)+1+1 by omega, Nat.cast_succ, add_smul, one_smul]
    linear_combination (norm := module) prev + he

/-- The exact vanishing combination of the six block directions. -/
theorem six_sum (p q : V) (t : ℝ) :
    (6*t) • (ray p q 0 + ray p q 1) +
    (11*t) • (ray p q 2 + ray p q 1) +
    (11*t) • (ray p q 2 + ray p q 3) +
    (11*t) • (ray p q 4 + ray p q 3) +
    (11*t) • (ray p q 4 + ray p q 5) +
    (6*t) • (ray p q 6 + ray p q 5) = 0 := by
  simp only [ray]
  module


set_option maxHeartbeats 800000 in
/-- For 12·11t steps the prescribed turn word forces sites 10t and
122t to be identical. Their indices differ whenever t is positive. -/
theorem rail_collision {A : ℕ → V} {t : ℕ} (ht : 0 < t)
    (hr : ∀ i, i+2 < 12*(11*t) → step A (i+2) =
      if target (11*t) i = target (11*t) (i+1)
      then (2/3 : ℝ) • step A (i+1) - step A i else step A i) :
    A (122*t) = A (10*t) := by
  let d := ray (step A 0) (step A 1)
  have run (b n l r : ℕ) (hb : b + n ≤ 66*t)
      (hw : ∀ j, b ≤ j → j < b+n →
        expo (11*t) (2*j) = l ∧ expo (11*t) (2*j+1) = r) :
      A (2*(b+n)) - A (2*b) = (n:ℝ) • (d l + d r) := by
    apply pair_run
    intro j hj hk
    rw [forced_steps (m:=11*t) (by omega) hr (2*j) (by omega), forced_steps (m:=11*t) (by omega) hr (2*j+1) (by omega),
        (hw j hj hk).1, (hw j hj hk).2]
  have h0 := run (5*t) (6*t) 0 1 (by omega) (by
    intro j hj hk
    unfold expo
    split_ifs <;> omega)
  rw [show 2*(5*t+6*t) = 22*t by omega, show 2*(5*t) = 10*t by omega,
      Nat.cast_mul, Nat.cast_ofNat] at h0
  have h1 := run (11*t) (11*t) 2 1 (by omega) (by
    intro j hj hk
    unfold expo
    split_ifs <;> omega)
  rw [show 2*(11*t+11*t) = 44*t by omega, show 2*(11*t) = 22*t by omega,
      Nat.cast_mul, Nat.cast_ofNat] at h1
  have h2 := run (22*t) (11*t) 2 3 (by omega) (by
    intro j hj hk
    unfold expo
    split_ifs <;> omega)
  rw [show 2*(22*t+11*t) = 66*t by omega, show 2*(22*t) = 44*t by omega,
      Nat.cast_mul, Nat.cast_ofNat] at h2
  have h3 := run (33*t) (11*t) 4 3 (by omega) (by
    intro j hj hk
    unfold expo
    split_ifs <;> omega)
  rw [show 2*(33*t+11*t) = 88*t by omega, show 2*(33*t) = 66*t by omega,
      Nat.cast_mul, Nat.cast_ofNat] at h3
  have h4 := run (44*t) (11*t) 4 5 (by omega) (by
    intro j hj hk
    unfold expo
    split_ifs <;> omega)
  rw [show 2*(44*t+11*t) = 110*t by omega, show 2*(44*t) = 88*t by omega,
      Nat.cast_mul, Nat.cast_ofNat] at h4
  have h5 := run (55*t) (6*t) 6 5 (by omega) (by
    intro j hj hk
    unfold expo
    split_ifs <;> omega)
  rw [show 2*(55*t+6*t) = 122*t by omega, show 2*(55*t) = 110*t by omega,
      Nat.cast_mul, Nat.cast_ofNat] at h5
  have hs := six_sum (step A 0) (step A 1) (t:ℝ)
  change (6*(t:ℝ)) • (d 0 + d 1) + (11*(t:ℝ)) • (d 2 + d 1) +
    (11*(t:ℝ)) • (d 2 + d 3) + (11*(t:ℝ)) • (d 4 + d 3) +
    (11*(t:ℝ)) • (d 4 + d 5) + (6*(t:ℝ)) • (d 6 + d 5) = 0 at hs
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5] at hs
  linear_combination (norm := module) hs

assert_kernel_only ray_step
assert_kernel_only forced_steps
assert_kernel_only six_sum
assert_kernel_only rail_collision

end

end TetraStereo.Combinatorics.HexagonStrip
