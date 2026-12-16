import TetraStereo.Combinatorics.UniversalMolFluxDepthRingCount
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingPairs

/-!
# A quartic count for crossing-free lifts of one labelled cycle

Keep the drawing, the edge lengths and the two named rails fixed.
Each pair of sign words fixes the heights up to common translation.
We retain reflected signs and do not quotient by any relabeling.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


namespace Ring
open HexagonStrip
variable {n i j : ℕ} {s t : ℝ} {z : Profile}

theorem joint_card (hn : 3 ≤ n) :
    Nat.card {w // Joint n w} = 2 * Nat.choose (2*n+5) 4 :=
  (Nat.card_congr (pairEquiv hn).symm).trans (packed_count n)

theorem twenty_two_exact :
    IsLeast {m : ℕ | ∃ p, Simple 5 p ∧ (levels 5 p).card = m} 8 ∧
    Nat.card {w // SimpleWord 5 w} = 32 ∧
    Nat.card {w // Joint 5 w} = 2730 :=
  ⟨eight,left_card (by decide),(joint_card (n := 5) (by decide)).trans (by decide)⟩

assert_kernel_only joint_card
assert_kernel_only twenty_two_exact
end Ring
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

