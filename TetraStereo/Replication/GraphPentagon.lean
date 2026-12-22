import TetraStereo.Replication.SplitOdd
import TetraStereo.Replication.SplitCycle
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# The five-cycle in the graph margin manuscript

The indices 0,...,4 correspond to A,...,E. The theorem `lower` applies to
every finite legal table, with no restriction on its positive entries
beyond the unit upper bound and the pair exclusions.
-/
noncomputable section
namespace Replication.GraphMargin.Pentagon
open Finset
universe v

private theorem sum_five (a : Fin 5 → ℕ) :
    ∑ i, a i = a 0 + (a 1 + (a 2 + (a 3 + a 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

def graph : Graph (Fin 5) where
  q := ![![0,2,0,0,3], ![2,0,5,0,0], ![0,5,0,3,0],
         ![0,0,3,0,4], ![3,0,0,4,0]]
  symm := by decide +kernel
  diag := by decide +kernel

def order : Fin 5 → ℕ := ![2,3,1,4,0]
def counts : Fin 5 → ℕ := ![4,14,1,8,1]

theorem entries (i : Fin 5) : paths graph order i = counts i := by
  let stepAt (s : Fin 5) := 1 + ∑ j, if order j < order s then graph.q s j * counts j else 0
  have he : ∀ s, stepAt s = counts s := by
    simp only [stepAt, sum_five]
    decide +kernel
  induction i using (measure order).wf.induction with
  | h i ih =>
    rw [paths, ← he i]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : order j < order i
    · rw [dif_pos e, if_pos e, ih j e]
    · simp [e]

theorem lower {J : Type v} [Fintype J] (g : Fin 5 → J → ℝ) (hg : Legal graph g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) : 28 ≤ ∑ j, w j := by
  have cycle : OddCycle (n := 1) graph := by unfold OddCycle; decide +kernel
  have h := delay_turn_bound graph graph (fun _ _ h => h) cycle.nonbipartite
    6 (by decide +kernel) g hg w hw
  have cost : 2 * Fintype.card (Fin 5) + (∑ i, ∑ j, graph.q i j) + 2 * 6 = 56 := by
    simp only [sum_five, Fintype.card_fin]
    decide +kernel
  omega

theorem example_value : Function.Injective order ∧ (∑ i, counts i) = 28 ∧
    Legal graph (gains (ordered graph order)) ∧
    ∀ i, ∑ j, gains (ordered graph order) i j * (counts j : ℝ) = 1 := by
  have hi : ∀ i j, order i = order j → i = j := by decide +kernel
  refine ⟨fun i j => hi i j, by rw [sum_five]; decide +kernel, ?_, ?_⟩
  · exact legal_gains (order_form graph order (fun i j => hi i j))
  · intro i
    have eq : (fun a b : Fin 5 => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin 5)) := Subsingleton.elim _ _
    have totals := unit_totals graph order i
    rw [eq] at totals
    simpa only [entries] using totals

#print axioms entries
#print axioms lower
#print axioms example_value
end Replication.GraphMargin.Pentagon
