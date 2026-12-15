import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module
import TetraStereo.Combinatorics.HexagonAlignment

/-!
# The carbon strip in three dimensions

Rungs `A i -- X i -- B i`, for `i = 0, …, L`, have rails along A and B.
Each two-edge path has endpoint squared distance 8/3 and each edge has unit
length. This exactly specifies ideal tetrahedral angles, with no torsion
conditions. No assumptions of a fixed projection or planar motion are made.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)

def det (a b c : V) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) +
  a 1 * (b 2 * c 0 - b 0 * c 2) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

def step (A : ℕ → V) (i : ℕ) : V := A (i+1) - A i

/-- A hand at index i records the determinant at A (i+1) in the
order of the preceding site, following site, then middle rung site. -/
def hand (A X : ℕ → V) (i : ℕ) : Bool :=
  decide (0 < det (A i - A (i+1)) (A (i+2) - A (i+1)) (X (i+1) - A (i+1)))

/-- The local edge and two-edge conditions on just one rail. -/
structure Rail (L : ℕ) (A X : ℕ → V) : Prop where
  rung : ∀ i, i ≤ L → ‖A i - X i‖ ^ 2 = 1
  bond : ∀ i, i < L → ‖A (i+1) - A i‖ ^ 2 = 1
  left : ∀ i, i < L → ‖A i - X (i+1)‖ ^ 2 = 8 / 3
  right : ∀ i, i < L → ‖A (i+1) - X i‖ ^ 2 = 8 / 3
  span : ∀ i, i+2 ≤ L → ‖A (i+2) - A i‖ ^ 2 = 8 / 3

/-- All local distance constraints on the two rails and their shared rungs. -/
structure Ideal (L : ℕ) (A X B : ℕ → V) : Prop where
  first : Rail L A X
  second : Rail L B X
  rung : ∀ i, i ≤ L → ‖A i - B i‖ ^ 2 = 8 / 3

end

end TetraStereo.Combinatorics.HexagonStrip
