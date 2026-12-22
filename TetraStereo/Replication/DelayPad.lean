import TetraStereo.Replication.DelayPositions

/-!
# A fixed finite domain for short integer wins

Replace repeated probes by distinct positions and pad the resulting table
with zero columns. Tests on the new table may repeat arbitrary positions,
including the padding. Dropping the padding preserves scores and can only shorten a test.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

private theorem extend_win {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (G : Graph I) (g : I → J → ℝ) (hg : Legal G g) (hw : ∀ i, 0 < ∑ j, g i j)
    (e : J ↪ K) : ∃ u : I → K → ℝ, Legal G u ∧ ∀ i, 0 < ∑ k, u i k := by
  classical
  let u := fun i => Function.extend e (g i) (fun _ => 0)
  have hit (i j) : u i (e j) = g i j := e.injective.extend_apply _ _ _
  have miss (i k) (h : ¬∃ j, e j = k) : u i k = 0 := Function.extend_apply' _ _ _ h
  have total (i) (p : K → ℝ) : ∑ k, u i k * p k = ∑ j, g i j * p (e j) := by
    have z (k) (_ : k ∈ univ) (h : k ∉ univ.map e) : u i k * p k = 0 := by
      have hn : ¬∃ j, e j = k := by simpa only [mem_map,mem_univ,true_and] using h
      rw [miss _ _ hn,zero_mul]
    rw [← sum_subset (subset_univ (univ.map e)) z,sum_map]
    simp only [hit]
  refine ⟨u,⟨?_,?_,?_⟩,?_⟩
  · intro i k
    by_cases h : ∃ j, e j = k
    · obtain ⟨j,rfl⟩ := h
      rw [hit]
      exact hg.cap i j
    · rw [miss i k h]
      exact zero_le_one
  · intro i l k hi hl
    by_cases h : ∃ j, e j = k
    · obtain ⟨j,rfl⟩ := h
      rw [hit] at hi hl
      exact hg.single i l j hi hl
    · rw [miss i k h] at hi
      exact (lt_irrefl _ hi).elim
  · intro i l ne w hs
    have bound : (∑ j, w (e j)) ≤ G.q i l + 1 := by
      have h := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ (univ.map e))
        (fun _ _ _ => Nat.zero_le _)
      rw [sum_map] at h
      exact h.trans hs
    rw [total i (fun k => (w k : ℝ)),total l (fun k => (w k : ℝ))]
    exact hg.block i l ne (fun j => w (e j)) bound
  · intro i
    have t := total i (fun _ => 1)
    simp only [mul_one] at t
    exact (hw i).trans_eq t.symm

/-- A strict win of length at most n gives a legal table on exactly n
positions whose all-ones word wins. -/
theorem pad_win {I J : Type*} [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) (n : ℕ) (hn : (∑ j, w j) ≤ n) :
    ∃ u : I → Fin n → ℝ, Legal G u ∧ ∀ i, 0 < ∑ j, u i j := by
  obtain ⟨leg,win,card⟩ := positions G g hg w hw
  have bound : Fintype.card (Σ j, Fin (w j)) ≤ Fintype.card (Fin n) := by
    rw [card,Fintype.card_fin]; exact hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  exact extend_win G _ leg win e

universe v

/-- Testing a single table size suffices even when the original probe
type is allowed to live in an arbitrary universe. -/
theorem pad_iff {I : Type*} [Fintype I] (G : Graph I) (n : ℕ) :
    (∃ (J : Type v) (_ : Fintype J) (g : I → J → ℝ) (w : J → ℕ),
      Legal G g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧ (∑ j, w j) ≤ n) ↔
    ∃ u : I → Fin n → ℝ, Legal G u ∧ ∀ i, 0 < ∑ j, u i j := by
  constructor
  · rintro ⟨J,inst,g,w,hg,hw,hn⟩
    exact pad_win G g hg w hw n hn
  · rintro ⟨u,hu,h⟩
    let e : Fin n ↪ ULift.{v} (Fin n) := Equiv.ulift.symm.toEmbedding
    obtain ⟨g,hg,hw⟩ := extend_win G u hu h e
    exact ⟨_,inferInstance,g,fun _ => 1,hg,by simpa using hw,by simp⟩

#print axioms pad_win
#print axioms pad_iff
end Replication.GraphMargin
