import TetraStereo.Combinatorics.UniversalMolFluxDepthRingResult
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingWordsShape

/-!
# Number of embedded labelled lifts with the initial depth set to zero

For n ≥ 3 the pairs of sign words need not be
enumerated. Count an orientation and a four-element subset.
Reflected profiles are counted separately.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


namespace Ring
open HexagonStrip
variable {n i j : ℕ} {s t : ℝ} {z : Profile}

theorem lifts_card (hn : 3 ≤ n) :
    Nat.card {h // Attained n h} = 2 * Nat.choose (2*n+5) 4 :=
  (shape_card n).trans (joint_card hn)

theorem lifts_22 : Nat.card {h // Attained 5 h} = 2730 :=
  (shape_card 5).trans twenty_two_exact.2.2

assert_kernel_only lifts_card
assert_kernel_only lifts_22
end Ring
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

