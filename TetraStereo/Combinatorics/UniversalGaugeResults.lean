import TetraStereo.Combinatorics.UniversalGaugeDichotomy
import TetraStereo.Combinatorics.UniversalGaugeFour
import TetraStereo.Combinatorics.UniversalGaugeStability
import TetraStereo.Combinatorics.UniversalGaugeReplay
import TetraStereo.Combinatorics.UniversalGaugeHistogram
import TetraStereo.Combinatorics.UniversalGaugeTransportSymmetry

/-!
# One assignment for every measurement

The finite decision procedure accepts a list of partial rows per site.
It assumes these lists are the domains to search. It does not enumerate
the continuous configuration space of a molecule. The ordinary and
squared pair solvers use separate orders. The comparison counts do not
bound arbitrary-precision arithmetic or the cost of producing the rows.

The ring reduction constructs two fixed spatial frames on the same
diamond-lattice cycle with terminal methyls. The long-range measured
pairs need not coincide with bonds. Colorability of a supplied graph
is equivalent to fitting those data at the lower of two exact thresholds.

The sign-word results take the optimal-mask rule or transfer formula
as input. The geometric derivation of these inputs for the 72-cycle
and the sharp probe searches are separate finite Python replays.
The Pell argument works for any histogram with fresh prime factors.
For all sizes through nine the factors are verified in the kernel.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge

assert_kernel_only models_iff
assert_kernel_only repair_minimal
assert_kernel_only witness_pair
assert_kernel_only solve_fits
assert_kernel_only solve_iff
assert_kernel_only solveMeter_bound
assert_kernel_only run_xyz
assert_kernel_only zero_recovers
assert_kernel_only stable
assert_kernel_only Palette.optimize_iff
assert_kernel_only Palette.optimize_sound
assert_kernel_only Palette.optimize_bound
assert_kernel_only Join.realize_iff
assert_kernel_only Join.realize_sound
assert_kernel_only Join.realize_bound
assert_kernel_only Tripod.turned_bend
assert_kernel_only Tripod.ring_reduction
assert_kernel_only Tripod.ringEquiv
assert_kernel_only Tripod.ring_exact
assert_kernel_only Transport.count_72
assert_kernel_only Transport.symmetry_iff
assert_kernel_only Probe.eleven_iff
assert_kernel_only Spectrum.recover_size
assert_kernel_only Spectrum.twelve

end TetraStereo.Combinatorics.UniversalStereo.Gauge
