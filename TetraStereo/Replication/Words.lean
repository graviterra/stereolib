import TetraStereo.Replication.Transpose
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max

/-!
# From continuous winning directions to actual words

Floor each count after scaling. The additive error on each row is at
most the sum of absolute values of its entries. This proves the homotopy
statement directly for the complexes realized by finite words.
-/

noncomputable section
namespace Replication.Dual
open Finset ContinuousMap
variable {α β : Type*} [Fintype α] [Fintype β]

def wordFace (V : α → β → ℝ) (p : α → ℝ) : Prop :=
  NN p ∧ ∑ i, p i = 1 ∧ ∃ c : β → ℕ, 0 < ∑ j, c j ∧
    ∀ i, 0 < p i → (∑ j, V i j * (c j : ℝ)) < 0

abbrev WordRealization (V : α → β → ℝ) := Subtype (wordFace V)

def counts (N : ℕ) (q : β → ℝ) (j : β) : ℕ := ⌊(N : ℝ) * q j⌋₊

lemma floor_error (a b : ℝ) (hb : 0 ≤ b) : a * (⌊b⌋₊ : ℝ) ≤ a * b + |a| := by
  have e : |(⌊b⌋₊ : ℝ) - b| ≤ 1 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hb))]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one b).le
  rw [← sub_le_iff_le_add', ← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) e

variable {V : α → β → ℝ} {p : α → ℝ} {q : β → ℝ}

omit [Fintype α] in
theorem count_error (V : α → β → ℝ) (nq : NN q) (N : ℕ) (i : α) :
    (∑ j, V i j * (counts N q j : ℝ)) ≤
      (N : ℝ) * pay V q i + ∑ j, |V i j| := by
  unfold pay
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm (N : ℝ) (V i j)]
  exact floor_error _ _ (mul_nonneg (Nat.cast_nonneg _) (nq j))

theorem count_budget (nq : NN q) (norm : ∑ j, q j = 1) (N : ℕ) :
    ∑ j, counts N q j ≤ N := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  calc
    ∑ j, (counts N q j : ℝ) ≤ ∑ j, (N : ℝ) * q j :=
      sum_le_sum (fun j _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (nq j)))
    _ = N := by rw [← mul_sum, norm, mul_one]

theorem wordFace_iff : wordFace V p ↔ face V p := by
  constructor
  · rintro ⟨hp, norm, c, _, wins⟩
    exact ⟨hp, norm, fun j => (c j : ℝ), fun j => Nat.cast_nonneg _, wins⟩
  · intro h
    have has : ∃ i, 0 < p i := by
      by_contra no
      have le : ∑ i, p i ≤ 0 := sum_nonpos (fun i _ => le_of_not_gt fun hi => no ⟨i, hi⟩)
      rw [h.2.1] at le
      exact one_pos.not_ge le
    obtain ⟨i₀, hi₀⟩ := has
    obtain ⟨hp, norm, q, nq, wins⟩ := h
    let threshold := fun i => (∑ j, |V i j|) / -pay V q i
    obtain ⟨i, _, largest⟩ := univ.exists_max_image threshold ⟨i₀, mem_univ _⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (threshold i)
    have good (a) (ha : 0 < p a) : (∑ j, V a j * (counts N q j : ℝ)) < 0 := by
      have lt := (largest a (mem_univ _)).trans_lt hN
      have hpos := neg_pos.mpr (wins a ha)
      have hb := (div_lt_iff₀ hpos).mp lt
      rw [mul_neg] at hb
      apply (count_error V nq N a).trans_lt
      simpa using add_lt_add_right hb ((N : ℝ) * pay V q a)
    refine ⟨hp, norm, counts N q, ?_, good⟩
    by_contra no
    have all_zero (j : β) : counts N q j = 0 :=
      Nat.eq_zero_of_le_zero ((single_le_sum (f := counts N q)
        (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (le_of_not_gt no))
    have bad := good i₀ hi₀
    simp [all_zero] at bad

/-- Homotopy equivalence on probability vectors supported on simultaneous
strict wins by a nonempty integral word, for every finite real score matrix. -/
def word_transpose (V : α → β → ℝ) :
    WordRealization V ≃ₕ WordRealization (tr V) := by
  have left : wordFace V = face V := funext fun _ => propext wordFace_iff
  have right : wordFace (tr V) = face (tr V) := funext fun _ => propext wordFace_iff
  unfold WordRealization
  rw [left, right]
  exact transpose_equiv V

#print axioms count_error
#print axioms count_budget
#print axioms wordFace_iff
#print axioms word_transpose

end Replication.Dual
