import TetraStereo.Combinatorics.UniversalMolClarParityAdaptive
import TetraStereo.Combinatorics.UniversalMolClarPatch38

/-! # Exact query counts for the 38-site solid patch -/
namespace TetraStereo.Clar.Patch38
open scoped Classical

theorem optimalPanel {m : ℕ} : Matching.Sufficient G.edge m ↔ 271 ≤ m :=
  Matching.exact_numbered disk (k := 136)
    ((@Nat.card_eq_fintype_card _ _).trans drawings)

theorem sharpPanel : Matching.Sharp G.edge 271 :=
  Matching.sharp_numbered disk (k := 136)
    ((@Nat.card_eq_fintype_card _ _).trans drawings)

theorem adaptivePanel : Matching.AdaptiveSharp G.edge 271 := sharpPanel.adaptive

assert_kernel_only optimalPanel
assert_kernel_only sharpPanel
assert_kernel_only adaptivePanel
end TetraStereo.Clar.Patch38
