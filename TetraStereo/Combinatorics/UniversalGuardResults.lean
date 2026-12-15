import TetraStereo.Combinatorics.UniversalGuardClosed
import TetraStereo.Combinatorics.UniversalGuardFanScene
import TetraStereo.Combinatorics.UniversalGuardFirst
import TetraStereo.Combinatorics.UniversalGuardLimit
import TetraStereo.Combinatorics.UniversalGuardMixed
import TetraStereo.Combinatorics.UniversalGuardPrime
import TetraStereo.Combinatorics.UniversalGuardReduce
import TetraStereo.Combinatorics.UniversalGuardScreen
import TetraStereo.Combinatorics.UniversalGuardSearch

/-! # Exact algebraic test sets and the loss of ring closure on finite grids

The ambient model has rational finite formulas and private pose variables
per word. The numerical cube enclosures are a separate arithmetic replay.
The formal spatial series is asymptotic. The precision statements concern
the exact critical relation, independent of rounded arithmetic.
-/
namespace TetraStereo.Combinatorics.Universal.Guard

assert_kernel_only rational_iff
assert_kernel_only centers_iff
assert_kernel_only Audit.ask_iff
assert_kernel_only Audit.ask_steps
assert_kernel_only Audit.compress
assert_kernel_only Panel.optimum
assert_kernel_only Panel.full_cube
assert_kernel_only Cage.compiled_iff
assert_kernel_only Cage.compiled_single_iff
assert_kernel_only Cage.no_rational
assert_kernel_only Cage.components
assert_kernel_only Bridge.compiled_iff
assert_kernel_only Bridge.free_compiled
assert_kernel_only Bridge.series
assert_kernel_only Bridge.lower_bound
assert_kernel_only Bridge.online_iff
assert_kernel_only Bridge.time
assert_kernel_only Bridge.spread
assert_kernel_only Bridge.Spread.minimum
assert_kernel_only Bridge.escapes
assert_kernel_only Bridge.rectangles
assert_kernel_only Bridge.prime_power_misses
assert_kernel_only Bridge.radix_between
assert_kernel_only Bridge.Endpoints.optimal
assert_kernel_only Bridge.lower340
assert_kernel_only Bridge.first340
assert_kernel_only Bridge.lower1494
assert_kernel_only Bridge.first1494
end TetraStereo.Combinatorics.Universal.Guard
