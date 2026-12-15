import TetraStereo.Combinatorics.HexagonRealizeEdges

/-!
# The geometric data of a strip with alternating interior turns

The step word includes a virtual direction at each end. Projection along
the central bisector controls the two terminal bends and the long spans.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

open scoped InnerProductSpace

structure StrictPlan (L : ℕ) (y u : ℕ → V) (t n : V) : Prop where
  step : ∀ i, i < L → y (i+1) = y i + u (i+1)
  unit : ∀ i, i ≤ L+1 → ‖u i‖^2 = 1
  adj : ∀ i, i ≤ L → ⟪u i, u (i+1)⟫_ℝ = 1/3
  orth : ∀ i, i ≤ L+1 → ⟪u i,t⟫_ℝ = 0
  height : ‖t‖^2 = 2/3
  norm : ‖n‖^2 = 3/2
  perp : ⟪n,t⟫_ℝ = 0
  center : ∀ i, 2 ≤ i → i < L → ⟪n,u i⟫_ℝ = 1
  left : -1/3 ≤ ⟪n,u 1⟫_ℝ
  right : -1/3 ≤ ⟪n,u L⟫_ℝ
  start : ⟪n,u 0⟫_ℝ ≤ ⟪n,u 1⟫_ℝ
  finish : ⟪n,u (L+1)⟫_ℝ ≤ ⟪n,u L⟫_ℝ

end TetraStereo.Combinatorics.HexagonStrip
