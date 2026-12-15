import TetraStereo.Combinatorics.HexagonClearance
import TetraStereo.Combinatorics.HexagonEnumeration
import TetraStereo.Combinatorics.HexagonStability
import TetraStereo.Combinatorics.HexagonStress

/-!
# Checked endpoints for the strip obstruction and clearance threshold

This focused entry point rechecks the axiom closures of the public
conclusions together. See the accompanying research note for model
definitions, index conventions and the boundary of the formalization.
-/

namespace TetraStereo.Combinatorics

-- Statements about actual spatial embeddings, with the prescribed hands.
assert_kernel_only HexagonStrip.five_impossible
assert_kernel_only HexagonStrip.five_releases
assert_kernel_only HexagonStrip.release_threshold
assert_kernel_only HexagonStrip.unbounded_embedded
assert_kernel_only HexagonStrip.some_test_is_large
assert_kernel_only HexagonStrip.unbounded_perturbed
assert_kernel_only HexagonStrip.robust_obstruction

-- The change from arbitrary arity to exactly two.
assert_kernel_only HexagonStrip.below_one
assert_kernel_only HexagonStrip.strict_iff
assert_kernel_only HexagonStrip.arity_cutoff
assert_kernel_only HexagonStrip.eight_words

-- Sharp characterization of the entire upper clearance interval.
assert_kernel_only HexagonStrip.below_floor
assert_kernel_only HexagonStrip.floor_iff
assert_kernel_only HexagonStrip.above_iff
assert_kernel_only HexagonStrip.floor_eight

-- The finite computation counts planar candidates.
assert_kernel_only HexagonEnumeration.total
assert_kernel_only HexagonEnumeration.counts

-- Independent metric results in arbitrary real inner product spaces.
assert_kernel_only HexagonAlignment.residual_bound
assert_kernel_only ContactAdamantane.rigid_cell
assert_kernel_only HexagonStress.stress_identity
assert_kernel_only HexagonStress.stability
assert_kernel_only HexagonStress.extremizers
assert_kernel_only HexagonStress.sharp

end TetraStereo.Combinatorics
