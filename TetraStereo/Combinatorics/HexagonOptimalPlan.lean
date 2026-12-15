import TetraStereo.Combinatorics.HexagonRealizeStrict

/-!
# End geometry of a strip with alternating interior hands

When the end step bends away from the bisector, its projection and the
projection of the corresponding virtual step are determined exactly.
The two arms adjacent to the first inner step then have a fixed sum.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

open scoped InnerProductSpace

structure OptimalPlan (L : ℕ) (y u : ℕ → V) (t n : V) : Prop
    extends StrictPlan L y u t n where
  leftOpt : ⟪n,u 1⟫_ℝ = 1 ∨
    (⟪n,u 1⟫_ℝ = -1/3 ∧ ⟪n,u 0⟫_ℝ = -11/9 ∧
      u 1 + u 3 = (2/3:ℝ) • u 2 ∧ u 4 = u 2)
  rightOpt : ⟪n,u L⟫_ℝ = 1 ∨
    (⟪n,u L⟫_ℝ = -1/3 ∧ ⟪n,u (L+1)⟫_ℝ = -11/9 ∧
      u L + u (L-2) = (2/3:ℝ) • u (L-1) ∧ u (L-3) = u (L-1))

end

end TetraStereo.Combinatorics.HexagonStrip
