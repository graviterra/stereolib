import Mathlib.Data.List.Sort

/-! # When does the shallow mass pass preserve the deep lexicographic order?

The input row lists child masses in the order of their complete branch keys.
The shallow comparison sorts these masses in descending order. If the shallow
rows tie, the deep comparison reads the original rows lexicographically.
This lemma concerns one group of children with equal earlier local labels.
-/
namespace TetraStereo.Combinatorics.PendantIsotopeRow

/-- Compare the descending rearrangements, then the given deep-order rows. -/
def stagedOrder (xs ys : List Nat) : Ordering :=
  let shallow := compare (xs.insertionSort (· ≥ ·)) (ys.insertionSort (· ≥ ·))
  if shallow = .eq then compare xs ys else shallow

/-- Every eligible pair has the same sign in the staged and deep-only orders.
Rows may have any common length up to the width and use mass ranks below k. -/
def Agrees (width k : Nat) : Prop :=
  ∀ xs ys : List Nat, xs.length = ys.length → xs.length ≤ width →
    (∀ x ∈ xs, x < k) → (∀ y ∈ ys, y < k) → stagedOrder xs ys = compare xs ys

private theorem sort_short (xs : List Nat) (h : xs.length ≤ 1) :
    xs.insertionSort (· ≥ ·) = xs := by
  match xs with
  | [] | [_] => rfl
  | _ :: _ :: _ => simp at h

theorem width_one {width k : Nat} (hd : width ≤ 1) : Agrees width k := by
  intro xs ys hlen hx _ _
  unfold stagedOrder
  rw [sort_short xs (by omega), sort_short ys (by omega)]
  simp

theorem singleton_alphabet {width k : Nat} (hk : k ≤ 1) : Agrees width k := by
  intro xs ys hlen _ hx hy
  have zero {x : Nat} (h : x < k) : x = 0 := by omega
  have ex := List.eq_replicate_of_mem (fun x h => zero (hx x h))
  have ey := List.eq_replicate_of_mem (fun y h => zero (hy y h))
  have same : xs = ys := ex.trans (by rw [hlen]; exact ey.symm)
  simp [same, stagedOrder]

private def binaryRows : List (List Nat) := [[], [0], [1], [0,0], [0,1], [1,0], [1,1]]

private theorem binary_mem (xs : List Nat) (h : xs.length ≤ 2) (hbit : ∀ x ∈ xs, x < 2) :
    xs ∈ binaryRows := by
  match xs with
  | [] => decide
  | [x] =>
    have : x = 0 ∨ x = 1 := by have := hbit x (by simp); omega
    rcases this with rfl | rfl <;> decide
  | [x,y] =>
    have hx : x = 0 ∨ x = 1 := by have := hbit x (by simp); omega
    have hy : y = 0 ∨ y = 1 := by have := hbit y (by simp); omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  | _ :: _ :: _ :: _ => simp at h

theorem two_binary_children {width k : Nat} (hd : width ≤ 2) (hk : k ≤ 2) :
    Agrees width k := by
  intro xs ys hlen hx hab hac
  have table : ∀ a ∈ binaryRows, ∀ b ∈ binaryRows,
      a.length = b.length → stagedOrder a b = compare a b := by decide
  exact table xs (binary_mem xs (by omega) (fun x h => lt_of_lt_of_le (hab x h) hk))
    ys (binary_mem ys (by omega) (fun y h => lt_of_lt_of_le (hac y h) hk)) hlen

/-- A binary alphabet already fails with three children. -/
theorem three_child_reversal :
    stagedOrder [0,1,1] [1,0,0] = .gt ∧ compare [0,1,1] [1,0,0] = .lt := by decide

/-- Two children already fail with three available masses. -/
theorem three_mass_reversal :
    stagedOrder [1,0] [0,2] = .lt ∧ compare [1,0] [0,2] = .gt := by decide

/-- Sharp row-width and isotope-alphabet threshold, including the empty cases. -/
theorem agrees_iff (width k : Nat) :
    Agrees width k ↔ width ≤ 1 ∨ k ≤ 1 ∨ (width ≤ 2 ∧ k ≤ 2) := by
  constructor
  · intro h
    by_contra outside
    have W : 2 ≤ width := by omega
    have K : 2 ≤ k := by omega
    by_cases wide : 3 ≤ width
    · have bad := h [0,1,1] [1,0,0] rfl (by simpa using wide)
        (by simp; omega) (by simp; omega)
      rw [three_child_reversal.1, three_child_reversal.2] at bad
      contradiction
    · have many : 3 ≤ k := by omega
      have bad := h [1,0] [0,2] rfl (by simpa using W)
        (by simp; omega) (by simp; omega)
      rw [three_mass_reversal.1, three_mass_reversal.2] at bad
      contradiction
  · rintro (hd | hk | ⟨hd, hk⟩)
    · exact width_one hd
    · exact singleton_alphabet hk
    · exact two_binary_children hd hk

private theorem compare_aligned_append (a b p q : List Nat) (hlen : a.length = b.length) :
    compare (a ++ p) (b ++ q) = (compare a b).then (compare p q) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, List.compare_cons_cons, ih ys hlen]
      cases compare x y <;> rfl

/-- For aligned FIFO records, read the first decisive staged child row, or
equivalently concatenate the deep mass rows and compare their two words.
The equal-length assumption applies to each corresponding pair of rows. -/
theorem aligned_fifo {width k : Nat} (h : Agrees width k) {left right : List (List Nat)}
    (aligned : List.Forall₂ (fun a b : List Nat => a.length = b.length ∧ a.length ≤ width ∧
      (∀ x ∈ a, x < k) ∧ (∀ y ∈ b, y < k)) left right) :
    left.compareLex stagedOrder right = compare left.flatten right.flatten := by
  induction aligned with
  | nil => rfl
  | cons hab _ ih =>
    obtain ⟨hlen, hd, ha, hb⟩ := hab
    rw [List.compareLex_cons_cons, h _ _ hlen hd ha hb, ih, List.flatten_cons, List.flatten_cons,
      compare_aligned_append _ _ _ _ hlen]

end TetraStereo.Combinatorics.PendantIsotopeRow
