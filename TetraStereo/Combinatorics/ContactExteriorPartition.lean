import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import TetraStereo.KernelOnly

/-! # Disjoint exterior rows at full capacity

Incidence rows are grouped by color. If rows of one color cannot overlap
and the total incidence count fills all color-point slots, each color
partitions the point set. A balanced character cannot have just one
nonzero row sum in a color. All statements allow arbitrary finite point,
row and color sets. Construction of the coloring is a separate step.
-/

namespace TetraStereo.Combinatorics.ContactExteriorPartition

open Finset
open scoped Classical
noncomputable section

variable {R X C : Type*} [Fintype X]

/-- A permutation reversing the sign of a function pairs off its sum. -/
theorem cancel (f : X → ℤ) (e : X ≃ X) (flip : ∀ x, f (e x) = -f x) :
    ∑ x, f x = 0 := by
  have h : ∑ x, f (e x) = ∑ x, f x :=
    Fintype.sum_equiv e _ f fun _ => rfl
  simp_rw [flip, sum_neg_distrib] at h
  omega

/-- A color is a packing when at most one of its rows contains each point. -/
def Packing (color : R → C) (cell : R → X → Prop) : Prop :=
  ∀ i j x, color i = color j → cell i x → cell j x → i = j

/-- Signed sum on one row, with no normalization. -/
def moment (cell : R → X → Prop) (f : X → ℤ) (i : R) : ℤ :=
  ∑ x, if cell i x then f x else 0

/-- On the cube, flipping a free sign gives such a permutation. -/
theorem free_cancel (cell : R → X → Prop) (f : X → ℤ) (i : R)
    (e : X ≃ X) (flip : ∀ x, f (e x) = -f x)
    (free : ∀ x, cell i (e x) ↔ cell i x) : moment cell f i = 0 := by
  apply cancel _ e
  intro x
  simp only [free, flip]
  split <;> simp

variable [Fintype R] [Fintype C]

/-- Total incidences equal the number of available color-point slots. -/
def Full (_color : R → C) (cell : R → X → Prop) : Prop :=
  (∑ i, ∑ x, if cell i x then 1 else 0) = Fintype.card C * Fintype.card X

/-- Every color partitions the points if the disjoint rows fill all slots. -/
theorem partition (color : R → C) (cell : R → X → Prop)
    (pack : Packing color cell) (full : Full color cell) (c : C) (x : X) :
    ∃! i, color i = c ∧ cell i x := by
  let count := fun (a : C) (y : X) =>
    ∑ i, if color i = a ∧ cell i y then (1 : ℕ) else 0
  have cap (a : C) (y : X) (_ : y ∈ univ) : count a y ≤ 1 := by
    unfold count
    by_cases h : ∃ i, color i = a ∧ cell i y
    · obtain ⟨i, hi, hy⟩ := h
      rw [sum_eq_single i]
      · simp [hi, hy]
      · intro j _ ne
        exact if_neg (fun h => ne (pack j i y (h.1.trans hi.symm) h.2 hy))
      · simp
    · have empty (i : R) : ¬(color i = a ∧ cell i y) := fun hi => h ⟨i, hi⟩
      simp [empty]
  have total : (∑ a, ∑ y, count a y) = ∑ _a : C, ∑ _y : X, (1 : ℕ) := by
    calc
      _ = ∑ a, ∑ i, ∑ y, if color i = a ∧ cell i y then (1 : ℕ) else 0 :=
        sum_congr rfl (fun _ _ => sum_comm)
      _ = ∑ i, ∑ y, ∑ a, if color i = a ∧ cell i y then (1 : ℕ) else 0 := by
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ = ∑ i, ∑ y, if cell i y then (1 : ℕ) else 0 := by
        refine sum_congr rfl (fun i _ => sum_congr rfl (fun y _ => ?_))
        by_cases h : cell i y <;> simp [h]
      _ = _ := by simpa [Full] using full
  have row := (sum_eq_sum_iff_of_le (fun a _ => sum_le_sum (cap a))).mp total c (mem_univ _)
  have slot := (sum_eq_sum_iff_of_le (cap c)).mp row x (mem_univ _)
  have hit : ∃ i, color i = c ∧ cell i x := by
    by_contra h
    have empty (i : R) : ¬(color i = c ∧ cell i x) := fun hi => h ⟨i, hi⟩
    simp [count, empty] at slot
  obtain ⟨i, hi, hx⟩ := hit
  exact ⟨i, ⟨hi, hx⟩, fun j hj => pack j i x (hj.1.trans hi.symm) hj.2 hx⟩

/-- Each color separately reproduces the sum of any integer function. -/
theorem recover (color : R → C) (cell : R → X → Prop)
    (pack : Packing color cell) (full : Full color cell) (c : C) (f : X → ℤ) :
    (∑ i, if color i = c then moment cell f i else 0) = ∑ x, f x := by
  calc
    _ = ∑ i, ∑ x, if color i = c ∧ cell i x then f x else 0 := by
      refine sum_congr rfl (fun i _ => ?_)
      by_cases h : color i = c <;> simp [h, moment]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun x _ => ?_)
      obtain ⟨i, hi, uniq⟩ := partition color cell pack full c x
      rw [sum_eq_single i]
      · exact if_pos hi
      · exact fun j _ ne => if_neg (fun h => ne (uniq j h))
      · simp

/-- One nonzero signed row sum forces a second in the same color. -/
theorem companion (color : R → C) (cell : R → X → Prop)
    (pack : Packing color cell) (full : Full color cell) (f : X → ℤ)
    (balanced : ∑ x, f x = 0) (i : R) (nz : moment cell f i ≠ 0) :
    ∃ j, j ≠ i ∧ color j = color i ∧ moment cell f j ≠ 0 := by
  by_contra! alone
  have h := recover color cell pack full (color i) f
  rw [balanced, sum_eq_single i] at h
  · exact nz (by simpa using h)
  · intro j _ ne
    split
    · exact alone j ne ‹color j = color i›
    · rfl
  · simp

/-- A nonempty cell on which the function is constant and nonzero cannot
be the only row in its color lacking a sign-reversing symmetry. -/
theorem obstruction (color : R → C) (cell : R → X → Prop)
    (pack : Packing color cell) (full : Full color cell) (f : X → ℤ)
    (balanced : ∑ x, f x = 0) (i : R) (x : X) (hx : cell i x) (nz : f x ≠ 0)
    (fixed : ∀ y, cell i y → f y = f x)
    (free : ∀ j, j ≠ i → color j = color i →
      ∃ e : X ≃ X, (∀ y, f (e y) = -f y) ∧ (∀ y, cell j (e y) ↔ cell j y)) :
    False := by
  have nonzero : moment cell f i ≠ 0 := by
    let s := univ.filter (cell i)
    have pos : 0 < s.card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    have h : moment cell f i = (s.card : ℤ) * f x := by
      rw [moment, ← sum_filter]
      calc
        _ = ∑ _y ∈ s, f x := sum_congr rfl fun y hy => fixed y (mem_filter.mp hy).2
        _ = _ := by rw [sum_const, Int.nsmul_eq_mul]
    rw [h]
    exact Int.mul_ne_zero (by omega) nz
  obtain ⟨j, ne, eq, hj⟩ := companion color cell pack full f balanced i nonzero
  obtain ⟨e, flip, invariant⟩ := free j ne eq
  exact hj (free_cancel cell f j e flip invariant)

end
end TetraStereo.Combinatorics.ContactExteriorPartition

assert_kernel_only TetraStereo.Combinatorics.ContactExteriorPartition.cancel
assert_kernel_only TetraStereo.Combinatorics.ContactExteriorPartition.free_cancel
assert_kernel_only TetraStereo.Combinatorics.ContactExteriorPartition.partition
assert_kernel_only TetraStereo.Combinatorics.ContactExteriorPartition.recover
assert_kernel_only TetraStereo.Combinatorics.ContactExteriorPartition.companion
assert_kernel_only TetraStereo.Combinatorics.ContactExteriorPartition.obstruction
