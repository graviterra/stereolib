import TetraStereo.Replication.Basis
import Mathlib.Data.Fintype.Card

/-!
# Compatible rankings through closed sets

Remove one extreme point at a time, keeping the prescribed closed set B
until all points outside B have been removed.
-/
namespace Replication
open Finset

variable {X : Type*} [DecidableEq X] {c : ClosureOperator (Finset X)}

lemma peel (ae : AntiExchange c) (h0 : c ∅ = ∅)
    {B S : Finset X} (hB : c B = B) (hs : c S = S) (hn : S.Nonempty) :
    ∃ p ∈ S, (p ∈ B → S ⊆ B) ∧ c (S.erase p) = S.erase p := by
  by_cases sb : S ⊆ B
  · obtain ⟨p, hp, _, h⟩ := erase_outside ae h0 hs
      ⟨empty_subset _, fun e => by
        obtain ⟨x, hx⟩ := hn
        exact notMem_empty _ (e hx)⟩
    exact ⟨p, hp, fun _ => sb, h⟩
  · have hi : c (S ∩ B) = S ∩ B :=
      Subset.antisymm
        (fun _ hz => mem_inter.mpr
          ⟨smaller_closed inter_subset_left hs hz, smaller_closed inter_subset_right hB hz⟩)
        (c.le_closure _)
    obtain ⟨p, hp, np, h⟩ := erase_outside ae hi hs
      ⟨inter_subset_left, fun e => sb (fun _ hx => (mem_inter.mp (e hx)).2)⟩
    exact ⟨p, hp, fun pb => False.elim (np (mem_inter.mpr ⟨hp, pb⟩)), h⟩

lemma rank_on (ae : AntiExchange c) (h0 : c ∅ = ∅)
    {B : Finset X} (hB : c B = B) (S : Finset X) (hs : c S = S) :
    ∃ r : X → ℕ, (∀ x ∈ S, r x < S.card) ∧
      (∀ x ∈ S, x ∈ B → ∀ y ∈ S, y ∉ B → r x < r y) ∧
      (∀ A ⊆ S, ∀ z ∈ c A, z ∉ A → ∃ y ∈ A, r z < r y) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | hn
    · subst S
      refine ⟨fun _ => 0, by simp, by simp, ?_⟩
      intro A h z hz
      exact False.elim (notMem_empty _ (smaller_closed h h0 hz))
    obtain ⟨p, hp, last, ht⟩ := peel ae h0 hB hs hn
    obtain ⟨r, bound, cut, dep⟩ := ih (S.erase p) (erase_ssubset hp) ht
    let r' := fun x => if x = p then (S.erase p).card else r x
    have top : r' p = (S.erase p).card := if_pos rfl
    have old (x) (hx : x ∈ S.erase p) : r' x = r x :=
      if_neg (mem_erase.mp hx).1
    have ahead (x) (hx : x ∈ S.erase p) : r' x < r' p := by
      rw [old x hx, top]
      exact bound x hx
    refine ⟨r', ?_, ?_, ?_⟩
    · intro x hx
      have lt : r' p < S.card := by rw [top]; exact card_lt_card (erase_ssubset hp)
      by_cases e : x = p
      · rwa [e]
      exact (ahead _ (mem_erase.mpr ⟨e, hx⟩)).trans lt
    · intro x hx xb y hy yb
      have xt : x ∈ S.erase p := mem_erase.mpr
        ⟨fun e => yb (last (e ▸ xb) hy), hx⟩
      by_cases e : y = p
      · rw [e]
        exact ahead _ xt
      have yt := mem_erase.mpr ⟨e, hy⟩
      rw [old _ xt, old _ yt]
      exact cut _ xt xb _ yt yb
    · intro A ha z hz zn
      by_cases pa : p ∈ A
      · have zt : z ∈ S.erase p := mem_erase.mpr
          ⟨fun e => zn (e.symm ▸ pa), smaller_closed ha hs hz⟩
        exact ⟨p, pa, ahead _ zt⟩
      have at' : A ⊆ S.erase p := by
        intro x hx
        exact mem_erase.mpr ⟨fun e => pa (e ▸ hx), ha hx⟩
      obtain ⟨y, hy, lt⟩ := dep A at' z hz zn
      exact ⟨y, hy, by rw [old _ (smaller_closed at' ht hz), old _ (at' hy)]; exact lt⟩

variable [Fintype X]

theorem compatible_rank (ae : AntiExchange c) (h0 : c ∅ = ∅) (B : Finset X) :
    ∃ r : X → ℕ, (∀ x, r x < Fintype.card X) ∧
      (∀ x ∈ c B, ∀ y ∉ c B, r x < r y) ∧
      (∀ A : Finset X, ∀ z ∈ c A, z ∉ A → ∃ y ∈ A, r z < r y) := by
  have h : c univ = univ := Subset.antisymm (subset_univ _) (c.le_closure _)
  obtain ⟨r, bound, cut, dep⟩ := rank_on ae h0 (c.idempotent B) univ h
  exact ⟨r, fun x => bound x (mem_univ _),
    fun x hx y hy => cut x (mem_univ _) hx y (mem_univ _) hy,
    fun A => dep A (subset_univ _)⟩

#print axioms compatible_rank

end Replication
