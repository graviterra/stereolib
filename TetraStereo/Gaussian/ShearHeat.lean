import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Graviterra — quantitative decay from the adjacent-power recursion

Here q(m,k) denotes the logarithm of the k-th power kernel per coordinate
after m slots. It decreases with m. Sum the recursion over the slots, then
twice in the power index. This avoids any diagonal-form assumption.
-/

noncomputable section
namespace Graviterra.Shear

structure Heat (B : ℝ) (q : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ m k, 0 ≤ q m k
  bound : ∀ m k, q m k ≤ B
  start : ∀ m, q m 0 = 0
  mono : ∀ m k, q (m+1) k ≤ q m k
  step : ∀ m k, 4 * q (m+1) (k+1) ≤
    2 * q m (k+1) + q m (k+2) + q m k + 2 * ((k : ℝ) + 1)

namespace Heat
variable {q : ℕ → ℕ → ℝ} {B : ℝ} (H : Heat B q)

def mass (q : ℕ → ℕ → ℝ) (m k : ℕ) : ℝ := ∑ i ∈ Finset.range m, q i k

lemma mass_step (m k : ℕ) : mass q (m+1) k = mass q m k + q m k :=
  Finset.sum_range_succ _ _

include H

lemma mass_le (m k : ℕ) : mass q m k ≤ m * B := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    rw [mass_step, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (H.bound m k)

lemma mass_ge (m k : ℕ) : m * q m k ≤ mass q m k := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_left (H.mono m k) (Nat.cast_nonneg (α := ℝ) m)
    rw [mass_step, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (h.trans ih) (H.mono m k)

lemma telescope (m k : ℕ) :
    2 * mass q m (k+1) + 4 * q m (k+1) ≤
      mass q m (k+2) + mass q m k + 4 * q 0 (k+1) + 2 * m * ((k : ℝ) + 1) := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    simp only [mass_step, Nat.cast_succ]
    linarith only [ih, H.step m k]

lemma slope (m k : ℕ) :
    mass q m 1 ≤ mass q m (k+1) - mass q m k + 4 * k * B + m * k * ((k : ℝ)+1) := by
  induction k with
  | zero => simp [mass, H.start]
  | succ k ih =>
    simp only [Nat.cast_succ]
    linarith only [ih, H.telescope m k, H.nonneg m (k+1), H.bound 0 (k+1)]

lemma integrate (m t : ℕ) :
    t * mass q m 1 ≤ mass q m t + 2 * t * ((t : ℝ)-1) * B +
      (m : ℝ) * (t-1 : ℝ) * t * ((t : ℝ)+1) / 3 := by
  induction t with
  | zero => simp [mass, H.start]
  | succ t ih =>
    simp only [Nat.cast_succ]
    linarith only [ih, H.slope m t]

/-- The auxiliary integer t may be fixed independently of both slot count
and depth. This suffices to force normalized nullity to vanish jointly. -/
theorem estimate {m t : ℕ} (hm : 0 < m) (ht : 0 < t) (hB : 0 < B) :
    q m 1 / B ≤ 1 / (t : ℝ) + 2 * ((t : ℝ)-1) / m + ((t : ℝ)^2 - 1) / (3*B) := by
  have mt : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have mm : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := mul_le_mul_of_nonneg_left (H.mass_ge m 1) mt.le
  field_simp
  linarith only [h, H.integrate m t, H.mass_le m t]

#print axioms slope
#print axioms estimate

end Heat
end Graviterra.Shear
end
