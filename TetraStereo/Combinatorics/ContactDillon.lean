import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import TetraStereo.KernelOnly

/-! # A sharp four-point range on one extra input bit

Binary words are finite supports with symmetric difference as addition.
On one selector slice take the first occupied coordinate, using the empty
word if there is none. On the other slice always return the empty word.
-/

namespace TetraStereo.Combinatorics.ContactDillon

open scoped symmDiff
open Finset

variable {k : ℕ}

abbrev Word (k : ℕ) := Finset (Fin k)
abbrev Input (k : ℕ) := Bool × Word k

def first (s : Word k) : Word k := if h : s.Nonempty then {s.min' h} else ∅

def color (a : Input k) : Word k := if a.1 then ∅ else first a.2

def plane (a b c d : Input k) : Prop :=
  (a.1 ^^ b.1) = (c.1 ^^ d.1) ∧ a.2 ∆ b.2 = c.2 ∆ d.2

def occurs (w : Word k) : Prop :=
  ∃ a b c d : Input k, plane a b c d ∧ color a ∆ color b ∆ (color c ∆ color d) = w

theorem color_small (a : Input k) : (color a).card ≤ 1 := by
  unfold color first
  split
  · simp
  split <;> simp

def repeatPair (a b c d : Word k) : Prop :=
  a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d

private theorem first_at {s u : Word k} (h : u.Nonempty) (hs : s ⊆ u)
    (hm : u.min' h ∈ s) : first s = {u.min' h} := by
  have hn : s.Nonempty := ⟨_, hm⟩
  have e : s.min' hn = u.min' h :=
    le_antisymm (s.min'_le _ hm) (u.min'_le _ (hs (s.min'_mem hn)))
  simp [first, hn, e]

/-- The earliest coordinate present in the union occurs at least twice. -/
theorem first_repeat {a b c d : Word k} (hp : a ∆ b = c ∆ d) :
    repeatPair (first a) (first b) (first c) (first d) := by
  let u := a ∪ b ∪ c ∪ d
  by_cases h : u.Nonempty
  · let i := u.min' h
    have hm : i ∈ a ∪ b ∪ c ∪ d := u.min'_mem h
    have he : i ∈ a ∆ b ↔ i ∈ c ∆ d := by rw [hp]
    have ha : i ∈ a → first a = {i} := first_at h (by unfold u; grind)
    have hb : i ∈ b → first b = {i} := first_at h (by unfold u; grind)
    have hc : i ∈ c → first c = {i} := first_at h (by unfold u; grind)
    have hd : i ∈ d → first d = {i} := first_at h (by unfold u; grind)
    simp only [mem_symmDiff] at he
    simp only [mem_union] at hm
    unfold repeatPair
    grind
  · have e := not_nonempty_iff_eq_empty.mp h
    simp [u] at e
    exact Or.inl (by rw [e.1, e.2.1])

theorem color_repeat {a b c d : Input k} (hp : plane a b c d) :
    repeatPair (color a) (color b) (color c) (color d) := by
  obtain ⟨h, hx⟩ := hp
  have hr := first_repeat hx
  unfold repeatPair at hr ⊢
  unfold color
  cases ha : a.1 <;> cases hb : b.1 <;> cases hc : c.1 <;> cases hd : d.1 <;>
    simp_all

theorem pair_small (a b : Input k) : (color a ∆ color b).card ≤ 2 := by
  exact (card_le_card symmDiff_subset_union).trans
    ((card_union_le _ _).trans (Nat.add_le_add (color_small a) (color_small b)))

theorem occurs_small {w : Word k} (hw : occurs w) : w.card ≤ 2 := by
  obtain ⟨a, b, c, d, hp, rfl⟩ := hw
  rcases color_repeat hp with h | h | h | h | h | h
  · rw [h, symmDiff_self, bot_symmDiff]
    exact pair_small c d
  · rw [symmDiff_symmDiff_symmDiff_comm, h, symmDiff_self, bot_symmDiff]
    exact pair_small b d
  · rw [symmDiff_comm (color c), symmDiff_symmDiff_symmDiff_comm, h, symmDiff_self, bot_symmDiff]
    exact pair_small b c
  · rw [symmDiff_comm (color a), symmDiff_symmDiff_symmDiff_comm, h, symmDiff_self, bot_symmDiff]
    exact pair_small a d
  · rw [symmDiff_symmDiff_symmDiff_comm, h, symmDiff_self, symmDiff_bot]
    exact pair_small a c
  · rw [h, symmDiff_self, symmDiff_bot]
    exact pair_small a b

/-- Crossing the two selector slices realizes any difference of two colors. -/
theorem crossing (a b : Word k) : occurs (first a ∆ first b) := by
  refine ⟨(false, a), (false, b), (true, a), (true, b), ⟨rfl, rfl⟩, ?_⟩
  simp [color]

theorem occurs_single (i : Fin k) : occurs {i} := by
  simpa [first] using crossing {i} ∅

theorem occurs_iff (w : Word k) : occurs w ↔ w.card ≤ 2 := by
  refine ⟨occurs_small, fun h => ?_⟩
  have hc : w.card = 0 ∨ w.card = 1 ∨ w.card = 2 := by omega
  rcases hc with e | e | e
  · rw [card_eq_zero.mp e]
    simpa using crossing (∅ : Word k) ∅
  · obtain ⟨i, rfl⟩ := card_eq_one.mp e
    exact occurs_single i
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp e
    have dis : Disjoint ({i} : Word k) {j} := by simp [hij]
    simpa [first, symmDiff_eq_union dis] using crossing {i} {j}

/-- The range has exactly the claimed size, including for zero output bits. -/
theorem range_card (k : ℕ) :
    ∃ r : Finset (Word k), (∀ w, w ∈ r ↔ occurs w) ∧ r.card = 1 + k + k * (k - 1) / 2 := by
  let s : Word k := univ
  refine ⟨s.powersetCard 0 ∪ s.powersetCard 1 ∪ s.powersetCard 2, ?_, ?_⟩
  · intro w
    simp only [mem_union, mem_powersetCard, s, subset_univ, true_and, occurs_iff]
    omega
  · have h : Disjoint (s.powersetCard 0 ∪ s.powersetCard 1) (s.powersetCard 2) := by
      rw [disjoint_left]
      grind
    have h' : Disjoint (s.powersetCard 0) (s.powersetCard 1) := by
      rw [disjoint_left]
      grind
    rw [card_union_of_disjoint h, card_union_of_disjoint h']
    simp [card_powersetCard, s, Nat.choose_two_right]

/-- If a linear component satisfies the affine parallelogram identity,
it is the zero functional on the entire output space. -/
theorem affine_component_zero (L : Word k → Bool)
    (linear : ∀ x y, L (x ∆ y) = (L x ^^ L y))
    (affine : ∀ a b c d, plane a b c d →
      (L (color a) ^^ L (color b)) = (L (color c) ^^ L (color d))) :
    ∀ w, L w = false := by
  have vanishes : ∀ w, occurs w → L w = false := by
    rintro w ⟨a, b, c, d, hp, rfl⟩
    simp only [linear, affine a b c d hp, Bool.xor_self]
  intro w
  induction w using Finset.induction_on with
  | empty => exact vanishes _ ((occurs_iff _).mpr (by simp))
  | @insert i t hi ih =>
    have hd : Disjoint ({i} : Word k) t := by simp [hi]
    have he : insert i t = ({i} : Word k) ∆ t := by rw [symmDiff_eq_union hd]; simp
    rw [he, linear, vanishes _ (occurs_single i), ih]
    rfl

end TetraStereo.Combinatorics.ContactDillon

assert_kernel_only TetraStereo.Combinatorics.ContactDillon.color_small
assert_kernel_only TetraStereo.Combinatorics.ContactDillon.first_repeat
assert_kernel_only TetraStereo.Combinatorics.ContactDillon.color_repeat
assert_kernel_only TetraStereo.Combinatorics.ContactDillon.pair_small
assert_kernel_only TetraStereo.Combinatorics.ContactDillon.occurs_small
assert_kernel_only TetraStereo.Combinatorics.ContactDillon.crossing
assert_kernel_only TetraStereo.Combinatorics.ContactDillon.occurs_single
assert_kernel_only TetraStereo.Combinatorics.ContactDillon.occurs_iff
assert_kernel_only TetraStereo.Combinatorics.ContactDillon.range_card
assert_kernel_only TetraStereo.Combinatorics.ContactDillon.affine_component_zero
