import TetraStereo.Replication.SplitCut
import TetraStereo.Replication.DelayTriangleActive
import TetraStereo.Replication.DelayPositions
import TetraStereo.Replication.DelayPrefix

/-!
# Unrestricted integer lower bounds from weighted cuts
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]

theorem delay_reserve (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ Z : I → I → ℕ, 2 * Fintype.card I + (∑ i, ∑ j, G.q i j) +
      (∑ i, ∑ j, Z i j) ≤ 2 * ∑ j, w j ∧
      ∀ (H : Graph I) (p : I → I → ℕ), CutPrices G H p →
      ∃ b : I → Bool, ∀ i j, (if b i = b j then p i j else 0) ≤ Z i j := by
  obtain ⟨leg,win,card⟩ := positions G g hg w hw
  obtain ⟨d,_,bound,edge⟩ :=
    activation G.q G.diag G.symm _ leg.single win (prefix_block G _ leg)
  obtain ⟨R,h⟩ := SplitFlow.direct G d (by
    intro i j pos
    have e := edge i j pos
    unfold SplitFlow.Can
    rw [G.symm j i]
    exact e)
  obtain ⟨Z,cost,ok⟩ := SplitFlow.reserve h
  refine ⟨Z,?_,ok⟩
  rw [card,sum_add_distrib] at bound
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at bound
  omega

theorem delay_cut_bound (G H : Graph I) (p : I → I → ℕ) (hp : CutPrices G H p)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ b : I → Bool, 2 * Fintype.card I + (∑ i, ∑ j, G.q i j) +
      (∑ i, ∑ j, if b i = b j then p i j else 0) ≤ 2 * ∑ j, w j := by
  obtain ⟨Z,cost,ok⟩ := delay_reserve G g hg w hw
  obtain ⟨b,hb⟩ := ok H p hp
  exact ⟨b,(Nat.add_le_add_left (sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j) _).trans cost⟩

/-- Prices from several subgraphs can be added when no edge is priced twice.
The different subgraphs need not have a common coloring. -/
theorem delay_cut_packing {L : Type*} [Fintype L] (G : Graph I) (H : L → Graph I)
    (p : L → I → I → ℕ) (hp : ∀ l, CutPrices G (H l) (p l))
    (unique : ∀ i j l k, 0 < p l i j → 0 < p k i j → l = k)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ b : L → I → Bool, 2 * Fintype.card I + (∑ i, ∑ j, G.q i j) +
      (∑ l, ∑ i, ∑ j, if b l i = b l j then p l i j else 0) ≤ 2 * ∑ j, w j := by
  obtain ⟨Z,cost,ok⟩ := delay_reserve G g hg w hw
  choose b hb using fun l => ok (H l) (p l) (hp l)
  refine ⟨b,(Nat.add_le_add_left ?_ _).trans cost⟩
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  by_cases h : ∃ l, 0 < p l i j
  · obtain ⟨l,hl⟩ := h
    rw [sum_eq_single l]
    · exact hb l i j
    · intro k _ ne
      have z := Nat.eq_zero_of_not_pos (fun hk => ne (unique i j k l hk hl))
      simp [z]
    · simp
  push Not at h
  simp [Nat.eq_zero_of_le_zero (h _)]

#print axioms delay_reserve
#print axioms delay_cut_bound
#print axioms delay_cut_packing
end Replication.GraphMargin
