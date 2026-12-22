import TetraStereo.Replication.GraphEdges
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# A six-vertex example for the static activation bounds

The graph is the 3-sun. Vertices 2, 3, 4 form a triangle. The three
other vertices complete one extra triangle each. The common prohibited
length is three, hence the common edge weight is two.
-/
namespace Replication.GraphMargin.DelaySun
open Finset

theorem sum_six (a : Fin 6 → ℕ) :
    ∑ i, a i = a 0 + (a 1 + (a 2 + (a 3 + (a 4 + a 5)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

def graph : Graph (Fin 6) where
  q := ![![0,0,2,2,0,0],
         ![0,0,2,0,2,0],
         ![2,2,0,2,2,0],
         ![2,0,2,0,2,2],
         ![0,2,2,2,0,2],
         ![0,0,0,2,2,0]]
  symm := by decide +kernel
  diag := by decide +kernel

/-- Ranks for the order 0,4,1,3,2,5. -/
def order : Fin 6 → ℕ := ![0,2,4,3,1,5]

/-- Entry i,j counts activations of i caused by j. The edge between
5 and 3 contributes one in each direction. -/
def transfers : Fin 6 → Fin 6 → ℕ :=
  ![![0,0,2,8,0,0],
    ![0,0,2,0,0,0],
    ![0,0,0,0,0,0],
    ![0,0,2,0,0,1],
    ![0,6,2,8,0,4],
    ![0,0,0,1,0,0]]

/-- The static necessary conditions on the ordered activation totals.
Here the row sum plus one counts all activated positions of a vertex. -/
theorem certificate :
    (∀ i, transfers i i = 0) ∧
    (∑ i, (1 + ∑ j, transfers i j)) = 42 ∧
    ∀ i j, 0 < graph.q i j →
      (1 + ∑ k, transfers i k ≤ transfers i j + transfers j i ∧
        graph.q i j * (1 + ∑ k, transfers i k) ≤
          (graph.q i j + 1) * transfers i j + transfers j i) ∨
      (1 + ∑ k, transfers j k ≤ transfers j i + transfers i j ∧
        graph.q i j * (1 + ∑ k, transfers j k) ≤
          (graph.q i j + 1) * transfers j i + transfers i j) := by
  simp only [sum_six]
  decide +kernel

#print axioms sum_six
#print axioms certificate
end Replication.GraphMargin.DelaySun
