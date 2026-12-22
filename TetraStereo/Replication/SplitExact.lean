import TetraStereo.Replication.SplitOdd
import TetraStereo.Replication.SplitCycle

/-!
# Unrestricted integer delay on every positively weighted odd cycle
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
universe v

/-- No order, coloring, or minimum is supplied by the caller. The
theorem finds a cheapest pair of incident edges and a legal order
attaining the resulting lower bound against all finite legal tables. -/
theorem odd_cycle_delay {n : ℕ} (G : Graph (Fin (2*n+3))) (h : OddCycle G) :
    ∃ (m a b : Fin (2*n+3)) (f : Fin (2*n+3) → ℕ),
      a ≠ b ∧ 0 < G.q m a ∧ 0 < G.q m b ∧
      (∀ i j k, j ≠ k → 0 < G.q i j → 0 < G.q i k →
        G.q m a * G.q m b ≤ G.q i j * G.q i k) ∧
      Cheapest G f ∧
      2 * (∑ i, paths G f i) = 2 * (2*n+3) + (∑ i, ∑ j, G.q i j) +
        2 * (G.q m a * G.q m b) ∧
      Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : Fin (2*n+3) → J → ℝ), Legal G g → ∀ w : J → ℕ,
        (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → (∑ i, paths G f i) ≤ ∑ j, w j := by
  choose a b c adj proper left right using h.cut
  let t := fun i => G.q i (a i) * G.q i (b i)
  obtain ⟨m,_,best⟩ := exists_min_image univ t univ_nonempty
  have lo : ∀ i j k, j ≠ k → 0 < G.q i j → 0 < G.q i k →
      G.q m (a m) * G.q m (b m) ≤ G.q i j * G.q i k := by
    intro i j k ne u v
    have z := best i (mem_univ i)
    rcases (adj i j).mp u with rfl|rfl <;> rcases (adj i k).mp v with rfl|rfl
    · exact (ne rfl).elim
    · exact z
    · rw [Nat.mul_comm (G.q i (b i))]
      exact z
    · exact (ne rfl).elim
  have ne : a m ≠ b m := by
    intro e
    have z := left m
    rw [e,right] at z
    contradiction
  obtain ⟨f,hf,count,legal,totals,least⟩ := delay_one_turn.{0,v} G G m (a m) (b m)
    (c m) (adj m) (proper m) (left m) (right m) (fun _ _ e => e) h.nonbipartite lo
  rw [Fintype.card_fin] at count
  have eq : (fun a b : Fin (2*n+3) => Classical.propDecidable (a = b)) =
      instDecidableEqFin (2*n+3) := Subsingleton.elim _ _
  rw [eq] at legal totals
  exact ⟨m,a m,b m,f,ne,(adj m _).mpr (Or.inl rfl),(adj m _).mpr (Or.inr rfl),
    lo,hf,count,legal,totals,least⟩

#print axioms odd_cycle_delay
end Replication.GraphMargin
