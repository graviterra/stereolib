import TetraStereo.Combinatorics.UniversalMolResonancePhaseSweep
import TetraStereo.Combinatorics.UniversalMolResonancePhaseSeam
import TetraStereo.Combinatorics.UniversalMolResonancePhaseWeak
import TetraStereo.Combinatorics.UniversalMolResonancePhaseParity
import TetraStereo.Combinatorics.UniversalMolResonancePhaseIllustration
import TetraStereo.Combinatorics.UniversalMolResonancePhaseMultiplicity
import TetraStereo.Combinatorics.UniversalMolResonancePhaseObstruction
import TetraStereo.Combinatorics.UniversalMolResonancePhasePanelB

/-!
# Six-spin phase diagram and the exact reentry window

Focused replay target for the research note in docs/papers/v6-ground-phases.
The variational criterion and four intercepts cover all real couplings.
The no-skip and zero-field results retain their exchange sign assumptions.
The comparison with the printed triplet formula is specific to Eq. (20)
of arXiv:2011.12266v1.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

-- Model to spectrum and the complex variational definition of a ground spin.
assert_kernel_only bottom_iff_det
assert_kernel_only ground_levels
assert_kernel_only diagram
assert_kernel_only diagram_complex

-- Field sweep, including the limit of independent triangles.
assert_kernel_only nonnegative_diagram
assert_kernel_only no_skip
assert_kernel_only opens_iff
assert_kernel_only decoupled_plateaus

-- Root-free zero-field selection, both directions of the window and its apex.
assert_kernel_only Shift.zero_field
assert_kernel_only Shift.switch
assert_kernel_only Shift.triplet_possible
assert_kernel_only Shift.reentry
assert_kernel_only Shift.window
assert_kernel_only Shift.illustrated
assert_kernel_only Shift.boundary_multiplicity
assert_kernel_only Shift.apex_five
assert_kernel_only Shift.apex_modes
assert_kernel_only Shift.seam_dimension
assert_kernel_only Shift.seam_ground
assert_kernel_only Shift.seam_five_iff
assert_kernel_only Shift.five_coexistence
assert_kernel_only Shift.return_root
assert_kernel_only Shift.singlet_return
assert_kernel_only Shift.complete_sweep

-- The weak-exchange residuals and permutation characters.
assert_kernel_only Shift.Weak.cancellations
assert_kernel_only Shift.Weak.gap
assert_kernel_only Shift.Weak.half
assert_kernel_only Parity.scalar
assert_kernel_only Parity.cubic
assert_kernel_only Parity.quartic
assert_kernel_only Parity.selection

-- Proposed triplet and a rational field at which the ordering reverses.
assert_kernel_only Obstruction.quartic_signed
assert_kernel_only Obstruction.all_signed
assert_kernel_only PanelB.crossing
assert_kernel_only PanelB.at_155
assert_kernel_only PanelB.ordering_at_155

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
