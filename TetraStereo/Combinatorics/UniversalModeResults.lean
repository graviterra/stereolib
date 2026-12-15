import TetraStereo.Combinatorics.UniversalModeActionDihedral
import TetraStereo.Combinatorics.UniversalModeActionReadout
import TetraStereo.Combinatorics.UniversalModeGluingSupport
import TetraStereo.Combinatorics.UniversalModeGramRank
import TetraStereo.Combinatorics.UniversalModeGraph
import TetraStereo.Combinatorics.UniversalModeRing
import TetraStereo.Combinatorics.UniversalModeHand
import TetraStereo.Combinatorics.UniversalModeTrianglesSmall

/-!
# Geometric realizability for commuting quadratic observations

For any incidence graph the rational cyclic profile decision checks
one spatial drawing with the required mean squared distances.
The graph dictates incidence, not prescribed individual bond lengths.
For a polygon the same test reduces to the Gram decision and a scalar
inequality for each lag. The meter covers the decision, not output
coordinates, bit complexity, energy or experimental observability.

Separate finite-action theorems control the arity of sign histograms.
The all-atom poses, path counts, and orientation statistics are checked
by the companion arithmetic replays outside Lean.
-/

namespace TetraStereo.Combinatorics.Universal.Mode
assert_kernel_only bounded_reduction
assert_kernel_only bounded_generic_witness
assert_kernel_only avoidance_iff
assert_kernel_only fixed_obstruction
assert_kernel_only embedded_gluing_iff
assert_kernel_only support_embedding_iff
assert_kernel_only profile_iff
assert_kernel_only positivePivots_iff
assert_kernel_only decideM_iff
assert_kernel_only decideM_steps
assert_kernel_only graphM_iff
assert_kernel_only graphM_steps
assert_kernel_only Hand.expand
assert_kernel_only Hand.reverse
assert_kernel_only Hand.transform
assert_kernel_only Hand.renumber
assert_kernel_only Hand.zero_of_improper
assert_kernel_only mean_gap
assert_kernel_only forced
assert_kernel_only apart_iff
assert_kernel_only clear_of_table
assert_kernel_only ringM_iff
assert_kernel_only ringM_steps
assert_kernel_only pair_histogram_eq
assert_kernel_only triangle_four_separation
assert_kernel_only Necklace.equivalent_iff_small
assert_kernel_only Action.equivalent_iff_small
assert_kernel_only Action.dihedral12
assert_kernel_only Action.AgreeBelow.erased
assert_kernel_only Action.AgreeBelow.retained
end TetraStereo.Combinatorics.Universal.Mode
