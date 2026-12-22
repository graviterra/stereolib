import TetraStereo.Replication.GraphEdges

/-!
# Adjoining one vertex with prescribed incident weights

The added vertex has index none. The old indices are embedded by some.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*}

def apex (G : Graph I) (r : I → ℕ) : Graph (Option I) where
  q
    | none, none => 0
    | some i, none => r i
    | none, some i => r i
    | some i, some j => G.q i j
  symm := by rintro (_|i) (_|j) <;> first | rfl | exact G.symm i j
  diag := by rintro (_|i) <;> first | rfl | exact G.diag i

def hits [Fintype J] (g : I → J → ℝ) (w : J → ℕ) (i : I) : ℕ :=
  ∑ j, if 0 < g i j then w j else 0

theorem apex_old (G : Graph I) (r : I → ℕ) (i j : I) :
    (apex G r).q (some i) (some j) = G.q i j := rfl

#print axioms apex_old
end Replication.GraphMargin
