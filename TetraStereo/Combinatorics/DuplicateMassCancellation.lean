import Mathlib.Data.List.Sort

/-! # Cancelling common masses in descending sibling rows

Masses can be any linearly ordered values. Compare actual expanded lists
lexicographically, including the usual strict-prefix convention.
-/
namespace TetraStereo.Combinatorics.DuplicateMassCancellation

variable {α : Type*} [LinearOrder α]

/-- Inserting the same value at its descending position preserves all three
comparison outcomes. The argument even works on unsorted input lists. -/
theorem compare_insert (x : α) (left right : List α) :
    compare (left.orderedInsert (· ≥ ·) x) (right.orderedInsert (· ≥ ·) x) =
      compare left right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => simp
    | cons b bs =>
      by_cases h : x ≥ b
      · simp [List.orderedInsert_cons, h]
      · simp [List.orderedInsert_cons, h, compare_lt_iff_lt.mpr (lt_of_not_ge h)]
  | cons a as ih =>
    cases right with
    | nil =>
      by_cases h : x ≥ a
      · simp [List.orderedInsert_cons, h]
      · simp [List.orderedInsert_cons, h, compare_gt_iff_gt.mpr (lt_of_not_ge h)]
    | cons b bs =>
      by_cases ha : x ≥ a <;> by_cases hb : x ≥ b
      · simp [List.orderedInsert_cons, ha, hb]
      · have hxb := lt_of_not_ge hb
        simp [List.orderedInsert_cons, ha, hb, compare_lt_iff_lt.mpr hxb,
          compare_lt_iff_lt.mpr (lt_of_le_of_lt ha hxb)]
      · have hxa := lt_of_not_ge ha
        simp [List.orderedInsert_cons, ha, hb, compare_gt_iff_gt.mpr hxa,
          compare_gt_iff_gt.mpr (lt_of_le_of_lt hb hxa)]
      · simp [List.orderedInsert_cons, ha, hb, ih]

/-- Compare the descending mass lists of two finite collections. -/
def rowOrder (left right : List α) : Ordering :=
  compare (left.insertionSort (· ≥ ·)) (right.insertionSort (· ≥ ·))

theorem cancel_common (copies left right : List α) :
    rowOrder (copies ++ left) (copies ++ right) = rowOrder left right := by
  induction copies with
  | nil => rfl
  | cons x xs ih =>
    simpa only [rowOrder, List.cons_append, List.insertionSort_cons, compare_insert] using ih

private theorem sort_perm {a b : List α} (h : a.Perm b) :
    a.insertionSort (· ≥ ·) = b.insertionSort (· ≥ ·) :=
  (((List.perm_insertionSort _ a).trans h).trans (List.perm_insertionSort _ b).symm).eq_of_pairwise'
    (List.pairwise_insertionSort _ a) (List.pairwise_insertionSort _ b)

/-- Copies may be arbitrarily interspersed in each row. Replacing the old
common copy multiset by any new common multiset leaves the comparison of the
genuine masses unchanged. The two genuine rows may have different lengths. -/
theorem replace_common {oldLeft oldRight newLeft newRight : List α}
    (oldCopies newCopies left right : List α)
    (ol : oldLeft.Perm (oldCopies ++ left)) (or' : oldRight.Perm (oldCopies ++ right))
    (nl : newLeft.Perm (newCopies ++ left)) (nr : newRight.Perm (newCopies ++ right)) :
    rowOrder oldLeft oldRight = rowOrder newLeft newRight := by
  unfold rowOrder
  rw [sort_perm ol, sort_perm or', sort_perm nl, sort_perm nr]
  exact (cancel_common oldCopies left right).trans (cancel_common newCopies left right).symm

end TetraStereo.Combinatorics.DuplicateMassCancellation
