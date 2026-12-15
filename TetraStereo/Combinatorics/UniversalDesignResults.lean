import TetraStereo.Combinatorics.UniversalDesignContinuity
import TetraStereo.Combinatorics.UniversalDesignIrrationalProbes
import TetraStereo.Combinatorics.UniversalDesignLanguages
import TetraStereo.Combinatorics.UniversalDesignToleranceMeter
import TetraStereo.Combinatorics.UniversalDesignOptimum
import TetraStereo.Combinatorics.UniversalDesignHidden

/-!
# Inverse spatial design, shared languages and exact manufacturing tolerances

The family compiler operates on supplied formulas and geometric rows.
The alternating and hidden tests operate on the exact scalar relations.
The auxiliary-site embedding is documented separately, including the
parts of the circuit construction outside the Lean statements.
-/
namespace TetraStereo.Combinatorics.Universal

assert_kernel_only Design.synth_joint
assert_kernel_only Design.synth_none
assert_kernel_only Design.synth_spec
assert_kernel_only Design.run_spec
assert_kernel_only Design.draw_spec
assert_kernel_only Design.reports_iff
assert_kernel_only Design.finest
assert_kernel_only Design.sharp_merger
assert_kernel_only Design.Stability.positive_iff
assert_kernel_only Flip.Fan.Design.inverse
assert_kernel_only Flip.Fan.Design.two_probes
assert_kernel_only Design.Alternation.online
assert_kernel_only Design.Readout.forcing
assert_kernel_only Design.Readout.precision
assert_kernel_only Design.Tolerance.compute_spec
assert_kernel_only Design.Optimum.sharp
assert_kernel_only Design.Corner.fixed_radius
assert_kernel_only Design.Corner.missing_face
assert_kernel_only Design.Hidden.alternation
assert_kernel_only Design.Hidden.single_hole

end TetraStereo.Combinatorics.Universal
