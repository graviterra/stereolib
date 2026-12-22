import TetraStereo.Combinatorics.FourLawRWCrossing
import TetraStereo.Combinatorics.FourLawSZNineteen
import TetraStereo.Combinatorics.FourLawSZOrbitFactor
import TetraStereo.Combinatorics.FourLawSZOrbitSym
import TetraStereo.Combinatorics.FourLawSZPrimePower
import TetraStereo.Combinatorics.FourLawSZResidual
import TetraStereo.Combinatorics.FourLawSZThree
/-! Focused compatibility and axiom audit of the new proof branches. -/
namespace TetraStereo.Four

assert_kernel_only Law.Spectral.Split.Fourfold.prime_bounds
#print axioms Law.Spectral.Split.Fourfold.prime_bounds
assert_kernel_only Law.Spectral.Split.Fourfold.parity_twelve
#print axioms Law.Spectral.Split.Fourfold.parity_twelve
assert_kernel_only Law.Spectral.Split.Fourfold.moving_twelve
#print axioms Law.Spectral.Split.Fourfold.moving_twelve
assert_kernel_only Law.Spectral.Split.Fourfold.register
#print axioms Law.Spectral.Split.Fourfold.register
assert_kernel_only Law.Spectral.Split.Fourfold.ten
#print axioms Law.Spectral.Split.Fourfold.ten
assert_kernel_only Law.Spectral.Split.Fourfold.rotation_align
#print axioms Law.Spectral.Split.Fourfold.rotation_align
assert_kernel_only Law.Spectral.Split.Fourfold.automatic_six
#print axioms Law.Spectral.Split.Fourfold.automatic_six
assert_kernel_only Law.Spectral.Split.Fourfold.cubic_six
#print axioms Law.Spectral.Split.Fourfold.cubic_six
assert_kernel_only Law.Spectral.Split.Fourfold.residual_six
#print axioms Law.Spectral.Split.Fourfold.residual_six
assert_kernel_only Law.Spectral.Split.Fourfold.anchor_six
#print axioms Law.Spectral.Split.Fourfold.anchor_six
assert_kernel_only Law.Spectral.Split.Fourfold.symmetric_six
#print axioms Law.Spectral.Split.Fourfold.symmetric_six
assert_kernel_only Law.Spectral.Split.Fourfold.reflected_six
#print axioms Law.Spectral.Split.Fourfold.reflected_six
assert_kernel_only Law.Spectral.Split.Fourfold.quotient_six
#print axioms Law.Spectral.Split.Fourfold.quotient_six
assert_kernel_only Law.Spectral.Split.Fourfold.At61.recovered
#print axioms Law.Spectral.Split.Fourfold.At61.recovered
assert_kernel_only Completion.spans_six
#print axioms Completion.spans_six
assert_kernel_only Completion.At19.first
#print axioms Completion.At19.first
assert_kernel_only Completion.At19.second
#print axioms Completion.At19.second
assert_kernel_only Completion.At19.same_pairs
#print axioms Completion.At19.same_pairs
assert_kernel_only Completion.At19.readings
#print axioms Completion.At19.readings
assert_kernel_only Completion.At19.separated
#print axioms Completion.At19.separated
assert_kernel_only Midpoint.SixCounts.stabilizer
#print axioms Midpoint.SixCounts.stabilizer
assert_kernel_only Midpoint.Gap.cubic_twelve
#print axioms Midpoint.Gap.cubic_twelve
assert_kernel_only Rotate.Rows.odd_full
#print axioms Rotate.Rows.odd_full
assert_kernel_only Rotate.Rows.no_eight
#print axioms Rotate.Rows.no_eight
assert_kernel_only Rotate.Rows.order_four
#print axioms Rotate.Rows.order_four
assert_kernel_only Rotate.affine_factors
#print axioms Rotate.affine_factors
assert_kernel_only Rotate.GramRows.two_factors
#print axioms Rotate.GramRows.two_factors
assert_kernel_only Rotate.triangle_three
#print axioms Rotate.triangle_three
assert_kernel_only Crossing.crossing
#print axioms Crossing.crossing

end TetraStereo.Four
