import TetraStereo.Combinatorics.UniversalMolClarCensus
import TetraStereo.Combinatorics.UniversalMolClarExamples

/-! # The matching counts for the two patches -/
namespace TetraStereo.Clar
open Search Matching
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem Patch28.drawings : Fintype.card (Drawing Patch28.G.edge) = 34 := by
  rw [Search.card (by decide +kernel)]
  decide +kernel

theorem Patch50.drawings : Fintype.card (Drawing Patch50.G.edge) = 680 := by
  rw [Search.card (by decide +kernel)]
  decide +kernel

assert_kernel_only Patch28.drawings
assert_kernel_only Patch50.drawings
end TetraStereo.Clar
