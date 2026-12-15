import TetraStereo.Combinatorics.UniversalBinaryStability

/-!
# Convex mixtures of rays omitting one specified neighbor

A spare neighbor is required at each mixture. A nonzero dependence
in an open half-space has coefficients of both signs, so the negative
side always supplies such a neighbor for the positive side.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonStrip Packing
variable {I : Type} [Fintype I]

def Mix (G : Net I) (i k : I) (w : I → ℝ) :=
  (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
    (∀ j, w j ≠ 0 → G.edge i j) ∧ w k = 0

def Spare (G : Net I) (p : I → V) (r : ℝ) :=
  ∀ i k, G.edge i k → ∀ w, Mix G i k w → 2*r ≤ ‖∑ j, w j • (p j - p i)‖

end TetraStereo.Combinatorics.Universal.Binary
