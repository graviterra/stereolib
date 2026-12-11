import TetraStereo.Combinatorics.DuplicateMassCancellation
import TetraStereo.Combinatorics.PendantIsotopeRow

/-! # Fork order for arbitrary row widths

Compare the auxiliary classes in inherited child order, or compare descending
class multisets first and use inherited order to break a multiset tie. These
are local row comparisons conditional on the inherited order and class labels.
-/
namespace TetraStereo.Combinatorics.ForkMultiplicityOrder

open DuplicateMassCancellation

variable {α : Type*} [LinearOrder α]

/-- The highest class with different copy counts occurs more often on the left. -/
def CountWins (xs ys : List α) : Prop :=
  ∃ c, ys.count c < xs.count c ∧ ∀ d, c < d → xs.count d = ys.count d

/-- The left row has the lower class at the first unequal child position. -/
def FirstLoses (xs ys : List α) : Prop :=
  ∃ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
    (∀ j, (h : j < i) → xs[j]'(h.trans hx) = ys[j]'(h.trans hy)) ∧ xs[i] < ys[i]

private theorem compare_lt_lex (xs ys : List α) : compare xs ys = .lt ↔ xs < ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp [List.compare_cons_cons, Ordering.then_eq_lt, compare_lt_iff_lt,
        List.cons_lt_cons_iff, ih]

theorem firstLoses_iff {xs ys : List α} (hlen : xs.length = ys.length) :
    FirstLoses xs ys ↔ compare xs ys = .lt := by
  rw [compare_lt_lex, List.lt_iff_exists]
  simp [FirstLoses, hlen]

private theorem count_above_head {a d : α} {xs : List α}
    (hs : (a :: xs).Pairwise (· ≥ ·)) (hd : a < d) : (a :: xs).count d = 0 := by
  apply List.count_eq_zero_of_not_mem
  rintro (hm : d ∈ a :: xs)
  rcases List.mem_cons.mp hm with rfl | hm
  · exact lt_irrefl _ hd
  · exact (not_le.mpr hd) ((List.pairwise_cons.mp hs).1 _ hm)

private theorem countWins_shared (a : α) {xs ys : List α} (h : CountWins xs ys) :
    CountWins (a :: xs) (a :: ys) := by
  obtain ⟨c, hc, ht⟩ := h
  exact ⟨c, by simpa [List.count_cons] using hc,
    fun d hd => by simp [List.count_cons, ht d hd]⟩

private theorem countWins_asymm {xs ys : List α} (h : CountWins xs ys) :
    ¬ CountWins ys xs := by
  obtain ⟨c, hc, hs⟩ := h
  rintro ⟨d, hd, ht⟩
  rcases lt_trichotomy c d with e | rfl | e
  · rw [hs d e] at hd
    omega
  · omega
  · rw [ht c e] at hc
    omega

private theorem sorted_gt_counts {xs ys : List α}
    (hx : xs.Pairwise (· ≥ ·)) (hy : ys.Pairwise (· ≥ ·))
    (hgt : compare xs ys = .gt) : CountWins xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hgt
  | cons x xs ih =>
    cases ys with
    | nil =>
      exact ⟨x, by simp, fun d hd => by simp [count_above_head hx hd]⟩
    | cons y ys =>
      rcases lt_trichotomy x y with h | rfl | h
      · simp [List.compare_cons_cons, compare_lt_iff_lt.mpr h] at hgt
      · apply countWins_shared
        exact ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2 (by simpa using hgt)
      · exact ⟨x, by simp [count_above_head hy h],
          fun d hd => by rw [count_above_head hx hd, count_above_head hy (h.trans hd)]⟩

private theorem row_gt_counts {xs ys : List α} (h : rowOrder xs ys = .gt) : CountWins xs ys := by
  obtain ⟨c, hc, ht⟩ := sorted_gt_counts (List.pairwise_insertionSort _ xs)
    (List.pairwise_insertionSort _ ys) h
  have px := (List.perm_insertionSort (· ≥ ·) xs).count_eq
  have py := (List.perm_insertionSort (· ≥ ·) ys).count_eq
  exact ⟨c, by simpa only [px, py] using hc,
    fun d hd => by simpa only [px, py] using ht d hd⟩

/-- The lexicographic comparison of the actual descending lists is determined
by the highest unequal multiplicity, even for rows of different lengths. -/
theorem rowOrder_gt_iff (xs ys : List α) : rowOrder xs ys = .gt ↔ CountWins xs ys := by
  refine ⟨row_gt_counts, fun hw => ?_⟩
  cases h : rowOrder xs ys with
  | gt => rfl
  | lt =>
    have swap : rowOrder ys xs = .gt := by
      unfold rowOrder at *
      rw [Std.OrientedOrd.eq_swap (a := ys.insertionSort (· ≥ ·))]
      simp [h]
    exact False.elim (countWins_asymm hw (row_gt_counts swap))
  | eq =>
    have hs : xs.insertionSort (· ≥ ·) = ys.insertionSort (· ≥ ·) := by simpa [rowOrder] using h
    have perm := (List.perm_insertionSort (· ≥ ·) xs).symm
    rw [hs] at perm
    obtain ⟨c, hc, _⟩ := hw
    rw [(perm.trans (List.perm_insertionSort _ ys)).count_eq] at hc
    omega

/-- A tied multiset comparison is equivalent to equality of every class count. -/
theorem rowOrder_eq_iff (xs ys : List α) : rowOrder xs ys = .eq ↔ ∀ c, xs.count c = ys.count c := by
  constructor
  · intro h
    have hs : xs.insertionSort (· ≥ ·) = ys.insertionSort (· ≥ ·) := by simpa [rowOrder] using h
    have perm := (List.perm_insertionSort (· ≥ ·) xs).symm
    rw [hs] at perm
    exact (perm.trans (List.perm_insertionSort _ ys)).count_eq
  · intro h
    cases he : rowOrder xs ys with
    | eq => rfl
    | gt =>
      obtain ⟨c, hc, _⟩ := row_gt_counts he
      rw [h] at hc
      omega
    | lt =>
      have hg : rowOrder ys xs = .gt := by
        unfold rowOrder at *
        rw [Std.OrientedOrd.eq_swap (a := ys.insertionSort (· ≥ ·))]
        simp [he]
      obtain ⟨c, hc, _⟩ := row_gt_counts hg
      rw [h] at hc
      omega

/-- Class-first with inherited-order tiebreak for any linearly ordered alphabet. -/
def classFirst (xs ys : List α) : Ordering := (rowOrder xs ys).then (compare xs ys)

theorem nat_classFirst (xs ys : List Nat) :
    classFirst xs ys = PendantIsotopeRow.stagedOrder xs ys := by
  unfold classFirst PendantIsotopeRow.stagedOrder rowOrder
  cases compare (xs.insertionSort (· ≥ ·)) (ys.insertionSort (· ≥ ·)) <;> rfl

/-- Exactly one row must lose at its first unequal coordinate and win on the
highest unequal class count. Equal multisets fall back to inherited order. -/
theorem disagrees_iff (xs ys : List α) (hlen : xs.length = ys.length) :
    classFirst xs ys ≠ compare xs ys ↔
      (FirstLoses xs ys ∧ CountWins xs ys) ∨ (FirstLoses ys xs ∧ CountWins ys xs) := by
  rw [firstLoses_iff hlen, firstLoses_iff hlen.symm, ← rowOrder_gt_iff, ← rowOrder_gt_iff]
  by_cases eqs : xs = ys
  · simp [eqs, classFirst, rowOrder]
  · have ne : compare xs ys ≠ .eq := by simpa using eqs
    unfold classFirst rowOrder
    rw [Std.OrientedOrd.eq_swap (a := ys) (b := xs),
        Std.OrientedOrd.eq_swap (a := ys.insertionSort (· ≥ ·)) (b := xs.insertionSort (· ≥ ·))]
    cases h : compare xs ys <;> cases compare (xs.insertionSort (· ≥ ·)) (ys.insertionSort (· ≥ ·)) <;>
      simp_all

theorem staged_disagrees_iff (xs ys : List Nat) (hlen : xs.length = ys.length) :
    PendantIsotopeRow.stagedOrder xs ys ≠ compare xs ys ↔
      (FirstLoses xs ys ∧ CountWins xs ys) ∨ (FirstLoses ys xs ∧ CountWins ys xs) := by
  rw [← nat_classFirst, disagrees_iff xs ys hlen]


/-- All length-three rows over the first k ranks, each in inherited order. -/
def triples (k : Nat) : List (List Nat) :=
  (List.range k).flatMap fun a => (List.range k).flatMap fun b =>
    (List.range k).map fun c => [a, b, c]

theorem mem_triples {xs : List Nat} {k : Nat} :
    xs ∈ triples k ↔ ∃ a < k, ∃ b < k, ∃ c < k, xs = [a,b,c] := by
  simp [triples, eq_comm]

/-- Orient each strict reversal by placing its inherited-order loser first. -/
def tripleReversals (k : Nat) : List (List Nat × List Nat) :=
  (triples k).flatMap fun xs => ((triples k).filter fun ys =>
    compare xs ys == .lt && PendantIsotopeRow.stagedOrder xs ys == .gt).map fun ys => (xs, ys)

theorem mem_tripleReversals {xs ys : List Nat} {k : Nat} :
    (xs, ys) ∈ tripleReversals k ↔ xs ∈ triples k ∧ ys ∈ triples k ∧
      compare xs ys = .lt ∧ PendantIsotopeRow.stagedOrder xs ys = .gt := by
  simp [tripleReversals, and_assoc]

/-- Among eight rows there is exactly one unordered binary reversal. -/
theorem binary_three_exact : tripleReversals 2 = [([0,1,1], [1,0,0])] := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Exact census among the 27 ternary rows (351 unordered pairs). -/
theorem ternary_three_exact : (tripleReversals 3).length = 54 ∧ (tripleReversals 3).Nodup := by
  decide

end TetraStereo.Combinatorics.ForkMultiplicityOrder
