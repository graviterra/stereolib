import TetraStereo.Combinatorics.UniversalPackingHeight
import TetraStereo.Combinatorics.UniversalPackingStressLocalHull
import TetraStereo.Combinatorics.UniversalPackingStressHull
import TetraStereo.Combinatorics.UniversalPackingRuntime
import TetraStereo.Combinatorics.UniversalPackingCriticalContacts
import TetraStereo.Combinatorics.UniversalPackingCriticalChecker
import TetraStereo.Combinatorics.UniversalPackingTightCubic
import TetraStereo.Combinatorics.UniversalPackingSegmentOptimal

/-!
# Shared placements, contact geometry and the local test for every height order

The force statement is about a given injective drawing. It certifies
regularity for all height orders. It does not test the existence of that
drawing. Exact real decision is a separate result for supplied finite
polynomial observations. The critical cage equations assume a particular
contact pattern. The global bridge optimum also uses a written argument
and interval arithmetic outside this import.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip

theorem Net.reconstruction_iff {I : Type} [Fintype I] (G : Net I) [DecidableRel G.edge]
    {p : I → V} (ip : Function.Injective p) :
    G.EveryHeight p ↔ G.AllForceHulls p :=
  (Net.every_iff ip).trans (G.force_hull_iff ip).symm

assert_kernel_only Net.reconstruction_iff
assert_kernel_only Net.every_iff
assert_kernel_only Net.force_hull_iff
assert_kernel_only Net.no_self_stress
assert_kernel_only Net.load_unique
assert_kernel_only Net.force_hull
assert_kernel_only Net.checked_witness
assert_kernel_only Net.contact_witness
assert_kernel_only Net.contact_order
assert_kernel_only Net.obtuse_iff
assert_kernel_only Net.Transverse.descend
assert_kernel_only Net.checked_sound
assert_kernel_only Net.checkedM_steps
assert_kernel_only Net.run
assert_kernel_only reconstruct_iff
assert_kernel_only reconstruct_tower
assert_kernel_only QuadraticTower.span
assert_kernel_only key_injective
assert_kernel_only joint_iff
assert_kernel_only names_length
assert_kernel_only Query.width
assert_kernel_only solveM_spec
assert_kernel_only segment_optimal
assert_kernel_only radius_optimal
assert_kernel_only radius_separation_iff
assert_kernel_only Critical.Checker.factor
assert_kernel_only Critical.Contacts.recover
assert_kernel_only Critical.delta_interval
assert_kernel_only Cage.common_tight
assert_kernel_only tightCubic_root
assert_kernel_only tightFloor_interval

end TetraStereo.Combinatorics.Universal.Packing
