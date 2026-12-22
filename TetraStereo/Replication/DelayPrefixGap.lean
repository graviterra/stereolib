import TetraStereo.Replication.DelayTriangle

/-!
# The response inequalities alone miss a position

On the triangle of weight two, double the response for each other
vertex present. The increments pass every two-row test, but the
resulting total is twelve and every winning word costs at least thirteen.
-/
namespace Replication.GraphMargin.DelayPrefixGap
open Finset
universe v

def graph : Graph (Fin 3) where
  q i j := if i = j then 0 else 2
  symm i j := by simp [eq_comm]
  diag i := by simp

def F (i : Fin 3) (S : Finset (Fin 3)) := 2 ^ (S.erase i).card

private theorem increase {i j : Fin 3} (ne : i ≠ j) {S : Finset (Fin 3)} (out : j ∉ S) :
    F i (insert j S) = F i S * 2 ∧ (F i S = 1 ∨ F i S = 2) := by
  have out' : j ∉ S.erase i := fun h => out (mem_erase.mp h).2
  have sub := erase_subset_erase i (subset_univ (insert j S))
  rw [erase_insert_of_ne ne.symm] at sub
  have h := card_le_card sub
  rw [card_insert_of_notMem out',card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at h
  constructor
  · unfold F
    rw [erase_insert_of_ne ne.symm,card_insert_of_notMem out',pow_succ]
  · rcases (show (S.erase i).card = 0 ∨ (S.erase i).card = 1 by omega) with e | e <;>
      simp [F,e]

/-- These are all the response conditions from the prefix law, together
with a strict separation from every unrestricted winning word. -/
theorem gap :
    (∀ i S, 0 < F i S) ∧ (∀ i, F i ∅ = 1) ∧ (∀ i, Monotone (F i)) ∧
    (∑ i, F i univ) = 12 ∧
    (∀ i j, i ≠ j → ∀ S T : Finset (Fin 3), j ∉ S → i ∉ T →
      graph.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S) ∧
    ∀ {J : Type v} [Fintype J] (g : Fin 3 → J → ℝ), Legal graph g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
        (∑ i, F i univ) < ∑ j, w j := by
  have total : (∑ i, F i univ) = 12 := by
    simp [F,card_erase_of_mem (mem_univ _)]
  refine ⟨fun _ _ => Nat.pow_pos (by decide),fun i => by simp [F],?_,total,?_,?_⟩
  · intro i S T h
    exact Nat.pow_le_pow_right (by decide) (card_le_card (erase_subset_erase i h))
  · intro i j e S T hs ht
    obtain ⟨a,b⟩ := increase e hs
    obtain ⟨c,d⟩ := increase e.symm ht
    rw [show graph.q i j = 2 from if_neg e,a,c]
    rcases b with b|b <;> rcases d with d|d <;> rw [b,d]
  · intro J _ g hg w hw
    rw [total]
    exact lt_of_lt_of_le (by decide) (delay_triangle_bound graph g hg w hw)

#print axioms gap
end Replication.GraphMargin.DelayPrefixGap
