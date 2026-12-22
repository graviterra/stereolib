import TetraStereo.Replication.GraphTables

/-!
# Expanding a word into positions

Retain the entire legal table on the copies. In particular the block
condition still tests arbitrary repetitions of a single position.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

theorem positions {I J : Type*} [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    Legal G (fun i (a : Σ j, Fin (w j)) => g i a.1) ∧
    (∀ i, 0 < ∑ a : (Σ j, Fin (w j)), g i a.1) ∧
    Fintype.card (Σ j, Fin (w j)) = ∑ j, w j := by
  refine ⟨⟨fun i a => hg.cap i a.1, fun i k a => hg.single i k a.1, ?_⟩, ?_, ?_⟩
  · intro i k e p hp
    rw [Fintype.sum_sigma] at hp
    simpa only [Fintype.sum_sigma,Nat.cast_sum,mul_sum] using
      hg.block i k e (fun j => ∑ a : Fin (w j), p ⟨j,a⟩) hp
  · intro i
    simpa [Fintype.sum_sigma,mul_comm] using hw i
  · simp [Fintype.card_sigma]

#print axioms positions
end Replication.GraphMargin
