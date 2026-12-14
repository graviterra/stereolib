import Mathlib.Data.Fintype.Card
import TetraStereo.KernelOnly

/-! # The arrow obstruction for quadratic sign lifts

An arrow points from a singly marked endpoint towards its receiver.
A pair with neither arrow is doubly marked. The color of a sender at a
receiver records the arm used there. The hypotheses encode consequences
of vanishing triples, without assuming a classification of the graph.
-/

namespace TetraStereo.Combinatorics.ContactArrows

open Finset

variable {V : Type*} {d : ℕ}

/-- The two endpoints of a doubly marked pair are distinct. -/
def Double (arrow : V → V → Prop) (i j : V) : Prop :=
  i ≠ j ∧ ¬arrow i j ∧ ¬arrow j i

/-- A double pair is witnessed by a common receiver with opposite colors.
Each arrow has at least d distinct third sites witnessing such a triangle.
The first argument of color is the sender, the second the receiver. -/
structure Marking (V : Type*) (d : ℕ) where
  arrow : V → V → Prop
  color : V → V → Bool
  asymm : ∀ {i k}, arrow i k → ¬arrow k i
  common : ∀ {i j}, Double arrow i j →
    ∃ k, arrow i k ∧ arrow j k ∧ color i k ≠ color j k
  witnesses : ∀ {i k}, arrow i k →
    ∃ S : Finset V, d ≤ S.card ∧
      ∀ j ∈ S, Double arrow i j ∧ arrow j k ∧ color i k ≠ color j k

namespace Marking

variable (g : Marking V d) {i k v : V}

theorem endpoints (a : g.arrow i k) : i ≠ k := by
  rintro rfl
  exact g.asymm a a

theorem sends (ne : i ≠ k) : (∃ j, g.arrow i j) ∨ (∃ j, g.arrow k j) := by
  by_cases a : g.arrow i k
  · exact Or.inl ⟨k, a⟩
  by_cases b : g.arrow k i
  · exact Or.inr ⟨i, b⟩
  obtain ⟨j, hij, _⟩ := g.common ⟨ne, a, b⟩
  exact Or.inl ⟨j, hij⟩

private theorem same_color {a b c : Bool} (h : a ≠ b) (h' : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- At least d senders have each color at a receiver. Take the witnesses
of the original arrow, then of an arrow supplied by those witnesses. -/
theorem incoming (hd : 0 < d) (a : g.arrow i k) :
    ∃ S : Finset V, 2 * d ≤ S.card ∧ ∀ j ∈ S, g.arrow j k := by
  classical
  obtain ⟨B, hB, b⟩ := g.witnesses a
  obtain ⟨j, hj⟩ := card_pos.mp (hd.trans_le hB)
  obtain ⟨C, hC, c⟩ := g.witnesses (b j hj).2.1
  have dis : Disjoint B C := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (c x hy).2.2 (same_color (b j hj).2.2 (b x hx).2.2)
  refine ⟨B ∪ C, ?_, fun x hx => ?_⟩
  · rw [card_union_of_disjoint dis, Nat.two_mul]
    exact Nat.add_le_add hB hC
  · rcases mem_union.mp hx with h | h
    · exact (b x h).2.1
    · exact (c x h).2.1

/-- Some receiver also sends. Otherwise any two senders into the sole
receiver would form a double pair and would have to differ in color. -/
theorem path (hd : 2 ≤ d) (a : g.arrow i k) :
    ∃ x y z, g.arrow x y ∧ g.arrow y z := by
  obtain ⟨B, hB, b⟩ := g.witnesses a
  obtain ⟨j, hj, l, hl, ne⟩ := one_lt_card.mp (hd.trans hB)
  obtain ⟨_, jk, cj⟩ := b j hj
  obtain ⟨_, lk, cl⟩ := b l hl
  by_cases jl : g.arrow j l
  · exact ⟨j, l, k, jl, lk⟩
  by_cases lj : g.arrow l j
  · exact ⟨l, j, k, lj, jk⟩
  obtain ⟨w, jw, _, diff⟩ := g.common ⟨ne, jl, lj⟩
  have wk : w ≠ k := by
    rintro rfl
    exact diff (same_color cj cl)
  rcases g.sends wk with ⟨z, wz⟩ | ⟨z, kz⟩
  · exact ⟨j, w, z, jw, wz⟩
  · exact ⟨i, k, z, a, kz⟩

/-- At a middle vertex the incoming neighbors, double neighbors, middle
vertex and outgoing target are disjoint. -/
theorem path_bound [Fintype V] (hd : 0 < d) (a : g.arrow i k) (b : g.arrow k v) :
    3 * d + 2 ≤ Fintype.card V := by
  classical
  obtain ⟨S, hS, hs⟩ := g.incoming hd a
  obtain ⟨T, hT, ht⟩ := g.witnesses b
  have dis : Disjoint S T := disjoint_left.mpr fun x hx hy =>
    (ht x hy).1.2.2 (hs x hx)
  have dk : k ∉ S ∪ T := by
    intro h
    rcases mem_union.mp h with h | h
    · exact g.endpoints (hs k h) rfl
    · exact (ht k h).1.1 rfl
  have dv : v ∉ S ∪ T := by
    intro h
    rcases mem_union.mp h with h | h
    · exact g.asymm b (hs v h)
    · exact (ht v h).1.2.1 b
  have bound := ((S ∪ T) ∪ {k, v}).card_le_univ
  have extra : Disjoint (S ∪ T) {k, v} := by
    simp [dk, dv]
  rw [card_union_of_disjoint extra, card_union_of_disjoint dis, card_pair (g.endpoints b)] at bound
  omega

include g in
/-- For d = 3 the local conditions require at least eleven vertices. -/
theorem lower_bound [Fintype V] (hd : 2 ≤ d) (hv : 2 ≤ Fintype.card V) :
    3 * d + 2 ≤ Fintype.card V := by
  have ne : 1 < (univ : Finset V).card := by rw [card_univ]; omega
  obtain ⟨u, _, w, _, huw⟩ := one_lt_card.mp ne
  have arrow : ∃ x y, g.arrow x y := by
    rcases g.sends huw with ⟨y, h⟩ | ⟨y, h⟩
    · exact ⟨u, y, h⟩
    · exact ⟨w, y, h⟩
  obtain ⟨x, y, a⟩ := arrow
  obtain ⟨i, k, v, b, c⟩ := g.path hd a
  exact g.path_bound (by omega) b c

end Marking

theorem eight_impossible [Fintype V] (hv : Fintype.card V = 8) (g : Marking V 3) : False := by
  have h := g.lower_bound (by decide) (by omega)
  omega

end TetraStereo.Combinatorics.ContactArrows

assert_kernel_only TetraStereo.Combinatorics.ContactArrows.Marking.endpoints
assert_kernel_only TetraStereo.Combinatorics.ContactArrows.Marking.sends
assert_kernel_only TetraStereo.Combinatorics.ContactArrows.Marking.incoming
assert_kernel_only TetraStereo.Combinatorics.ContactArrows.Marking.path
assert_kernel_only TetraStereo.Combinatorics.ContactArrows.Marking.path_bound
assert_kernel_only TetraStereo.Combinatorics.ContactArrows.Marking.lower_bound
assert_kernel_only TetraStereo.Combinatorics.ContactArrows.eight_impossible
