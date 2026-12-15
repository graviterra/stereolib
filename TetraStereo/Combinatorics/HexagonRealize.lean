import TetraStereo.Combinatorics.HexagonRealizeLocal
import TetraStereo.Combinatorics.HexagonSpacing

/-!
# An explicit embedding from a repaired code

The coordinate construction meets every unit bond and angular constraint.
The distance estimate simultaneously excludes all contacts shorter than a
unit between distinct rungs. Within a rung the three distances are fixed.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

/-- Every pair of atoms on different rungs has distance at least one. -/
def Separated (L : ℕ) (A X B : ℕ → V) : Prop :=
  ∀ i j, i < j → j ≤ L → ∀ p q,
    p = A i ∨ p = B i ∨ p = X i →
    q = A j ∨ q = B j ∨ q = X j →
    1 ≤ ‖p - q‖

/-- An adjacent walk on the four directions with the two extremes
sufficiently far apart gives an actual strip with the specified hands. -/
theorem realize {L : ℕ} {w : ℕ → ℕ}
    (hw : ∀ i, i ≤ L+1 → w i < 4)
    (hadj : ∀ i, i ≤ L → w i + 1 = w (i+1) ∨ w (i+1) + 1 = w i)
    (hmiss : ∀ i j, i ≤ L+1 → j ≤ L+1 → i ≤ j+10 → j ≤ i+10 → w i = 0 → w j ≠ 3) :
    ∃ A X B, Ideal L A X B ∧ Separated L A X B ∧
      ∀ i, i+2 ≤ L → hand A X i = decide (w (i+1) < w (i+2)) := by
  refine ⟨_, _, _, Four.ideal hw hadj, ?_, Four.indexed_hand hw hadj⟩
  intro i j hij hj p q hp hq
  apply HexagonSpacing.separated Four.ortho Four.dot
    (fun k _ => Four.shift w k) hw hadj hmiss i j hij hj p q
  · simpa only [Four.outer, Four.mid, sub_eq_add_neg] using hp
  · simpa only [Four.outer, Four.mid, sub_eq_add_neg] using hq

assert_kernel_only realize

end

end TetraStereo.Combinatorics.HexagonStrip
