import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import TetraStereo.KernelOnly

/-! # Four-term reconstruction from odd products with two channel costs

A channel index includes its frequency and its parity under the mirror.
Only the odd channels need local witnesses. A single short global witness
pays for the even channels and also makes opposite pairs comparable, so
local coverage is needed on just one side. The existence of the witnesses
and recovery of a common shift from four-term data are separate questions.
-/

namespace TetraStereo.Combinatorics.GradedReconstruction

variable {I G K : Type*} [AddCommGroup G] [Field K]

/-- Each odd entry costs `p`, each even entry costs `p - 1`, with `p ≥ 1`. -/
def cost (p : ℕ) (grade : I → Bool) (w : List I) : ℕ :=
  w.length * (p - 1) + w.countP grade

/-- A supported odd zero-sum word of length at most five through each
occupied odd entry, written with that entry at the front. -/
def Covered (freq : I → G) (grade : I → Bool) (X : I → K) : Prop :=
  ∀ a, grade a = true → X a ≠ 0 → ∃ t : List I,
    freq a + (t.map freq).sum = 0 ∧ t.countP grade % 2 = 0 ∧
    t.length ≤ 4 ∧ (t.map X).prod ≠ 0

variable {freq : I → G} {grade : I → Bool} {X Y : I → K}

/-- For the target a :: r, replace the opposite b in a witness b :: t
by r. Multiplying the resulting identity by the opposite-pair identity
allows cancellation of the original nonzero witness. -/
private theorem replace_entry
    (agree : ∀ w : List I, (w.map freq).sum = 0 → w.countP grade % 2 = 1 →
      w.length ≤ 7 → (w.map X).prod = (w.map Y).prod)
    (cover : Covered freq grade X)
    (a b : I) (gb : grade b = true) (opp : freq b = -freq a)
    (sx : X a ≠ 0 → X b ≠ 0) (sy : Y a ≠ 0 → Y b ≠ 0)
    (pair : X a * X b = Y a * Y b)
    (r : List I) (zero : freq a + (r.map freq).sum = 0)
    (odd : r.countP grade % 2 = 1) (size : r.length ≤ 3) :
    X a * (r.map X).prod = Y a * (r.map Y).prod := by
  by_cases ha : X a = 0
  · have hy : Y a = 0 := by
      by_contra h
      exact mul_ne_zero h (sy h) (by rw [← pair, ha, zero_mul])
    rw [ha, hy, zero_mul, zero_mul]
  have hb := sx ha
  obtain ⟨t, total, even, short, nz⟩ := cover b gb hb
  have common := agree (b :: t) (by simpa using total)
    (by rw [List.countP_cons_of_pos gb]; omega) (by rw [List.length_cons]; omega)
  have sum : (r.map freq).sum = freq b := by
    rw [opp, ← zero_add (r.map freq).sum, ← neg_add_cancel (freq a), add_assoc, zero, add_zero]
  have replaced := agree (r ++ t)
    (by rw [List.map_append, List.sum_append, sum, total])
    (by rw [List.countP_append]; omega) (by rw [List.length_append]; omega)
  simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append] at common replaced
  apply mul_right_cancel₀ (mul_ne_zero hb nz)
  rw [mul_mul_mul_comm, pair, replaced, mul_mul_mul_comm (Y a) (Y b), ← common]

/-- Odd observations up to the weighted bound determine all zero-sum
products of length at most four. The length-eight padding case has at most
three odd entries and therefore saves five units of cost. -/
theorem weighted_four (p : ℕ) (hp : 1 ≤ p)
    (agree : ∀ w : List I, (w.map freq).sum = 0 → w.countP grade % 2 = 1 →
      cost p grade w ≤ max (7 * p) (8 * p - 5) → (w.map X).prod = (w.map Y).prod)
    (witness : ∃ t : List I, (t.map freq).sum = 0 ∧ t.countP grade % 2 = 1 ∧
      t.length ≤ 4 ∧ (t.map X).prod ≠ 0)
    (cover : Covered freq grade X)
    (flip : I → I) (neg : ∀ a, freq (flip a) = -freq a) (same : ∀ a, grade (flip a) = grade a)
    (sx : ∀ a, X a ≠ 0 → X (flip a) ≠ 0) (sy : ∀ a, Y a ≠ 0 → Y (flip a) ≠ 0)
    (w : List I) (zero : (w.map freq).sum = 0) (short : w.length ≤ 4) :
    (w.map X).prod = (w.map Y).prod := by
  have seven (v : List I) (total : (v.map freq).sum = 0) (odd : v.countP grade % 2 = 1)
      (size : v.length ≤ 7) : (v.map X).prod = (v.map Y).prod := by
    apply agree v total odd
    unfold cost
    have := Nat.mul_le_mul_right (p - 1) size
    have : v.countP grade ≤ v.length := List.countP_le_length
    omega
  by_cases odd : w.countP grade % 2 = 1
  · exact seven w zero odd (by omega)
  obtain ⟨t, total, parity, size, nz⟩ := witness
  have common := seven t total parity (by omega)
  have pad (v : List I) (sum : (v.map freq).sum = 0) (even : v.countP grade % 2 = 0)
      (small : v.length ≤ 2 ∨ (v.length ≤ 4 ∧ v.countP grade = 0)) :
      (v.map X).prod = (v.map Y).prod := by
    have sum' : ((v ++ t).map freq).sum = 0 := by
      rw [List.map_append, List.sum_append, sum, total, zero_add]
    have odd' : (v ++ t).countP grade % 2 = 1 := by rw [List.countP_append]; omega
    have eq : ((v ++ t).map X).prod = ((v ++ t).map Y).prod := by
      rcases small with two | ⟨four, none⟩
      · exact seven _ sum' odd' (by rw [List.length_append]; omega)
      apply agree _ sum' odd'
      unfold cost
      rw [List.countP_append, none]
      have bound : (v ++ t).length ≤ 8 := by rw [List.length_append]; omega
      have := Nat.mul_le_mul_right (p - 1) bound
      have : t.countP grade ≤ t.length := List.countP_le_length
      omega
    simp only [List.map_append, List.prod_append, ← common] at eq
    exact mul_right_cancel₀ nz eq
  by_cases none : w.countP grade = 0
  · exact pad w zero (by omega) (.inr ⟨short, none⟩)
  obtain ⟨a, mem, ga⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero none)
  obtain ⟨l, r, h⟩ := List.append_of_mem mem
  have perm : w.Perm (a :: (l ++ r)) := h ▸ List.perm_middle
  rw [(perm.map X).prod_eq, (perm.map Y).prod_eq]
  rw [(perm.map freq).sum_eq, List.map_cons, List.sum_cons] at zero
  rw [perm.countP_eq grade, List.countP_cons_of_pos ga] at odd
  rw [perm.length_eq, List.length_cons] at short
  have pair := pad [a, flip a] (by simp [neg])
    (by simp [same, ga]) (.inl (by simp))
  simp only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one] at pair ⊢
  exact replace_entry seven cover a (flip a) ((same a).trans ga) (neg a)
    (sx a) (sy a) pair _ zero (by omega) (by omega)

assert_kernel_only TetraStereo.Combinatorics.GradedReconstruction.weighted_four

end TetraStereo.Combinatorics.GradedReconstruction
