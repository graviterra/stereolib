import TetraStereo.KernelOnly

/-! # From common realizations to covering numbers

Each letter records the two bits in one distance-two pair. An omitted
word specifies the product of the complements of its individual letters.
The two geometric hypotheses below are separate from this calculation.
No finiteness of the underlying space of molecular shapes is required.
-/

namespace TetraStereo.Combinatorics.BackboneCapacity

inductive Pair where
  | aa | ab | ba | bb
deriving DecidableEq

open Pair
abbrev Word := List Pair

def Box : Word → Word → Prop
  | [], [] => True
  | d :: ds, x :: xs => d ≠ x ∧ Box ds xs
  | _, _ => False

variable {α β : Type}

def Covers (n : Nat) (supports : α → Word → Prop) (rows : List α) : Prop :=
  ∀ w : Word, w.length = n → ∃ b ∈ rows, supports b w

def Budget (n m : Nat) (supports : α → Word → Prop) : Prop :=
  ∃ rows : List α, rows.length ≤ m ∧ Covers n supports rows

/-- Replace whole sets of simultaneously possible readings. The chosen
target for each row is independent of the individual reading. -/
theorem transfer {n m : Nat} {p : α → Word → Prop} {q : β → Word → Prop}
    (h : ∀ b, ∃ c, ∀ w, w.length = n → p b w → q c w) :
    Budget n m p → Budget n m q := by
  intro source
  obtain ⟨rows, size, cover⟩ := source
  let f b := Classical.choose (h b)
  refine ⟨rows.map f, by simpa using size, ?_⟩
  intro w len
  obtain ⟨b, mem, hw⟩ := cover w len
  exact ⟨f b, List.mem_map.mpr ⟨b, mem, rfl⟩, Classical.choose_spec (h b) w len hw⟩

/-- Rows of an irrelevant length cover no target and need no geometric witness.
An inhabited shape type permits replacement of those empty rows. -/
theorem budget_iff {n m : Nat} [Nonempty α] (p : α → Word → Prop)
    (obstruction : ∀ b, ∃ d, ∀ w, w.length = n → p b w → Box d w)
    (realization : ∀ d : Word, d.length = n → ∃ b, ∀ w, Box d w → p b w) :
    Budget n m p ↔ Budget n m Box := by
  refine ⟨transfer obstruction, transfer ?_⟩
  intro d
  by_cases h : d.length = n
  · obtain ⟨b, hb⟩ := realization d h
    exact ⟨b, fun w _ => hb w⟩
  · refine ⟨Classical.choice (inferInstance : Nonempty α), ?_⟩
    intro w len hit
    have same : ∀ a b : Word, Box a b → a.length = b.length := by
      intro a
      induction a with
      | nil => intro b; cases b <;> simp [Box]
      | cons i a ih =>
        intro b
        cases b with
        | nil => simp [Box]
        | cons j b =>
          intro hb
          exact congrArg Nat.succ (ih b ((show i ≠ j ∧ Box a b from hb).2))
    exact False.elim (h ((same d w hit).trans len))

def slice (x : Pair) : List Word → List Word
  | [] => []
  | [] :: rows => slice x rows
  | (d :: ds) :: rows => if d = x then slice x rows else ds :: slice x rows

theorem sliced {x : Pair} {xs : Word} {rows : List Word}
    (h : ∃ d ∈ rows, Box d (x :: xs)) :
    ∃ ds ∈ slice x rows, Box ds xs := by
  induction rows with
  | nil => simp at h
  | cons a rows ih =>
    obtain ⟨d, m, hd⟩ := h
    rcases List.mem_cons.mp m with e | mem
    · subst a
      cases d with
      | nil => simp [Box] at hd
      | cons i ds =>
        simp only [Box] at hd
        exact ⟨ds, by simp [slice, hd.1], hd.2⟩
    · obtain ⟨b, mb, hb⟩ := ih ⟨d, mem, hd⟩
      refine ⟨b, ?_, hb⟩
      cases a with
      | nil => exact mb
      | cons j ys =>
        by_cases g : j = x <;> simp [slice, g, mb]


theorem slice_sum (rows : List Word) :
    (slice aa rows).length + (slice ab rows).length +
    (slice ba rows).length + (slice bb rows).length ≤ 3 * rows.length := by
  induction rows with
  | nil => decide
  | cons d rows ih =>
    cases d with
    | nil => simp only [slice, List.length_cons]; omega
    | cons i ds => cases i <;> simp [slice] <;> omega

def lower : Nat → Nat
  | 0 => 1
  | k+1 => (4 * lower k + 2) / 3

theorem box_lower (k : Nat) (rows : List Word) (h : Covers k Box rows) :
    lower k ≤ rows.length := by
  induction k generalizing rows with
  | zero =>
    obtain ⟨d, hd, _⟩ := h [] rfl
    cases rows with
    | nil => simp at hd
    | cons => simp [lower]
  | succ k ih =>
    have bound (x : Pair) : lower k ≤ (slice x rows).length := by
      apply ih
      intro xs len
      exact sliced (h (x :: xs) (by simp [len]))
    have ha := bound aa
    have hb := bound ab
    have hc := bound ba
    have hd := bound bb
    have total := slice_sum rows
    rw [lower]
    omega

/-- Only the missing-pair condition is needed for necessity. -/
theorem shape_lower {k m : Nat} {p : α → Word → Prop}
    (obstruction : ∀ b, ∃ d, ∀ w, w.length = k → p b w → Box d w)
    (h : Budget k m p) : lower k ≤ m := by
  obtain ⟨rows, size, cover⟩ := transfer obstruction h
  exact Nat.le_trans (box_lower k rows cover) size

assert_kernel_only TetraStereo.Combinatorics.BackboneCapacity.transfer
assert_kernel_only TetraStereo.Combinatorics.BackboneCapacity.budget_iff
assert_kernel_only TetraStereo.Combinatorics.BackboneCapacity.sliced
assert_kernel_only TetraStereo.Combinatorics.BackboneCapacity.slice_sum
assert_kernel_only TetraStereo.Combinatorics.BackboneCapacity.box_lower
assert_kernel_only TetraStereo.Combinatorics.BackboneCapacity.shape_lower

end TetraStereo.Combinatorics.BackboneCapacity

