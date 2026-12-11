import Mathlib.Data.Nat.Choose.Sum
import TetraStereo.Combinatorics.PendantIsotopeRow

/-! # Reversals at an unmarked fork with two constitutionally ordered children

Each row gives the two auxiliary classes in the same strict constitutional
order. Larger natural numbers represent senior classes. One comparison reads
the row directly. The other reads its descending rearrangement first, using
the original row to break a tie. The results concern these two comparisons
conditional on the child order and classes.
-/
namespace TetraStereo.Combinatorics.UnmarkedForkOrder

open PendantIsotopeRow

/-- Orient a reversal with the raw-lexicographically smaller row on the left. -/
def Reverses (a b c d : Nat) : Prop :=
  compare [a,b] [c,d] = .lt ∧ stagedOrder [a,b] [c,d] = .gt

private theorem sorted_pair (a b : Nat) :
    [a,b].insertionSort (· ≥ ·) = [max a b, min a b] := by
  rcases le_total b a with h | h
  · simp [h]
  · by_cases e : a = b
    · simp [e]
    · have hn : ¬ b ≤ a := by omega
      simp [hn, max_eq_right h, min_eq_left h]

private theorem raw_lt (a b c d : Nat) :
    compare [a,b] [c,d] = .lt ↔ a < c ∨ a = c ∧ b < d := by
  simp [List.compare_cons_cons, Ordering.then_eq_lt, Nat.compare_eq_lt]

private theorem raw_gt (a b c d : Nat) :
    compare [a,b] [c,d] = .gt ↔ c < a ∨ a = c ∧ d < b := by
  simp [List.compare_cons_cons, Ordering.then_eq_gt, Nat.compare_eq_gt]

/-- The left second slot must either exceed both opposing slots, or tie the
right first slot and leave the left first slot above the right second slot. -/
theorem reverses_iff (a b c d : Nat) :
    Reverses a b c d ↔ a < c ∧ ((c < b ∧ d < b) ∨ (b = c ∧ d < a)) := by
  unfold Reverses stagedOrder
  simp only [sorted_pair]
  have drop_tie (x y : Ordering) :
      (x = .lt ∧ (if y = .eq then x else y) = .gt) ↔ x = .lt ∧ y = .gt := by
    cases x <;> cases y <;> decide
  rw [drop_tie, raw_lt, raw_gt]
  omega

/-- Every disagreement reverses strict priority in one of the two orientations.
In particular neither procedure turns a strict priority into a tie. -/
theorem disagrees_iff (a b c d : Nat) :
    stagedOrder [a,b] [c,d] ≠ compare [a,b] [c,d] ↔
      Reverses a b c d ∨ Reverses c d a b := by
  suffices h : ∀ xs ys : List Nat, stagedOrder xs ys ≠ compare xs ys ↔
      (compare xs ys = .lt ∧ stagedOrder xs ys = .gt) ∨
      (compare ys xs = .lt ∧ stagedOrder ys xs = .gt) from h [a,b] [c,d]
  intro xs ys
  by_cases e : xs = ys
  · simp [e, stagedOrder]
  · have ne : compare xs ys ≠ .eq := by simpa using e
    unfold stagedOrder
    rw [Std.OrientedOrd.eq_swap (a := ys) (b := xs),
        Std.OrientedOrd.eq_swap (a := ys.insertionSort (· ≥ ·)) (b := xs.insertionSort (· ≥ ·))]
    cases h : compare xs ys <;>
      cases compare (xs.insertionSort (· ≥ ·)) (ys.insertionSort (· ≥ ·)) <;> simp_all

/-- Every unordered three-class reversal occurs once, oriented by the raw row. -/
theorem three_class_reversals {a b c d : Nat}
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) :
    Reverses a b c d ↔
      (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 0) ∨
      (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 1) ∨
      (a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 0) := by
  rw [reverses_iff]
  omega

open Finset

instance (a b c d : Nat) : Decidable (Reverses a b c d) := by
  unfold Reverses
  infer_instance

/-- Count all raw-losing/staged-winning orientations among the k² rows. -/
def reversalCount (k : Nat) : Nat :=
  ∑ b ∈ range k, ∑ c ∈ range k, ∑ a ∈ range k,
    ((range k).filter (fun d => Reverses a b c d)).card

private theorem filter_lt_range {t k : Nat} (h : t ≤ k) :
    (range k).filter (· < t) = range t := by
  ext i
  simp
  omega

private theorem sum_cutoff {t k : Nat} (h : t ≤ k) (f : Nat → Nat) :
    (∑ i ∈ range k, if i < t then f i else 0) = ∑ i ∈ range t, f i := by
  rw [← sum_filter, filter_lt_range h]

private theorem sum_indices (k : Nat) : ∑ i ∈ range k, i = k.choose 2 := by
  induction k with
  | zero => decide
  | succ k ih => rw [sum_range_succ, ih, Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]

private theorem choices_at_right_first {b c k : Nat} (hb : b < k) (hc : c < k) :
    (∑ a ∈ range k, ((range k).filter (fun d => Reverses a b c d)).card) =
      (if c < b then c * b else 0) + (if c = b then b.choose 2 else 0) := by
  simp_rw [reverses_iff]
  rcases lt_trichotomy c b with h | rfl | h
  · simp only [h, ne_of_lt h, ne_of_gt h, false_and, or_false, true_and, if_true,
      if_false, add_zero]
    have count (a : Nat) : ((range k).filter (fun d => a < c ∧ d < b)).card =
        if a < c then b else 0 := by
      by_cases ha : a < c <;> simp [ha, filter_lt_range hb.le]
    simp_rw [count]
    rw [sum_cutoff hc.le (fun _ => b)]
    simp
  · simp only [lt_irrefl, false_and, true_and, false_or, if_false, if_true, zero_add]
    have count (a : Nat) : ((range k).filter (fun d => a < c ∧ d < a)).card =
        if a < c then a else 0 := by
      by_cases ha : a < c
      · simp [ha, filter_lt_range (by omega : a ≤ k)]
      · simp [ha]
    simp_rw [count]
    rw [sum_cutoff hc.le (fun i => i), sum_indices]
  · simp [not_lt_of_ge h.le, ne_of_lt h, ne_of_gt h]

/-- For each fixed left second slot b the count is (b+1) choose(b,2).
Summing over b gives three times choose(k+1,4), including k = 0, 1 and 2. -/
theorem reversalCount_eq (k : Nat) : reversalCount k = 3 * (k + 1).choose 4 := by
  unfold reversalCount
  have per_slot (b : Nat) (hb : b ∈ range k) :
      (∑ c ∈ range k, ∑ a ∈ range k, ((range k).filter (fun d => Reverses a b c d)).card) =
        (b + 1).choose 3 * 3 := by
    simp only [mem_range] at hb
    rw [sum_congr rfl (fun c hc => choices_at_right_first hb (mem_range.mp hc)), sum_add_distrib,
      sum_cutoff hb.le (fun c => c * b), ← sum_mul, sum_indices]
    simp [hb]
    rw [← Nat.add_one_mul_choose_eq b 2]
    ring
  rw [sum_congr rfl per_slot, ← sum_mul]
  suffices h : (∑ b ∈ range k, (b + 1).choose 3) = (k + 1).choose 4 by rw [h, mul_comm]
  clear per_slot
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (k + 1) 3, add_comm]

end TetraStereo.Combinatorics.UnmarkedForkOrder
