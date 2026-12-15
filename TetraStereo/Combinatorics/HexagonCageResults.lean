import TetraStereo.Combinatorics.HexagonResults
import TetraStereo.Combinatorics.HexagonCageComponent
import TetraStereo.Combinatorics.HexagonCageCount
import TetraStereo.Combinatorics.HexagonFrameWidth
import TetraStereo.Combinatorics.HexagonFramePoles
import TetraStereo.Combinatorics.HexagonHydrogenAnchored
import TetraStereo.Combinatorics.HexagonHydrogenCensus
import TetraStereo.Combinatorics.HexagonOrbit

/-!
# Overlapping six-rings, from graph input to spatial realizations

The public closure includes the earlier strip results. The separate
HexagonCageReplay module runs executable regression tests and contributes
no assumptions or lemmas here. The formal graph input is symmetric
adjacency on a finite type, a complete atom list and ordered sign requests.
-/

namespace TetraStereo.Combinatorics

-- Cover discovery, both local normal forms and the forced poles.
assert_kernel_only HexagonFrame.Two.normal
assert_kernel_only HexagonFrame.Three.normal
assert_kernel_only HexagonCage.Model.girth
assert_kernel_only HexagonCage.Form.pair_agree
assert_kernel_only HexagonCage.findCover_component
assert_kernel_only HexagonCage.findCover_length
assert_kernel_only HexagonCage.findCover_width

-- An exact rational test of a word, then of the graph. A failed cover
-- search alone never certifies infeasibility.
assert_kernel_only HexagonCage.hit_iff
assert_kernel_only HexagonCage.word_iff
assert_kernel_only HexagonCage.choices_length
assert_kernel_only HexagonCage.Cover.enumerates
assert_kernel_only HexagonCage.Cover.congruent_iff
assert_kernel_only HexagonCage.Cover.proper_iff
assert_kernel_only HexagonCage.Cover.two_senses
assert_kernel_only HexagonCage.Cover.one_sense
assert_kernel_only HexagonCage.inventory_iff
assert_kernel_only HexagonCage.inventory_equiv
assert_kernel_only HexagonCage.inventory_count
assert_kernel_only HexagonCage.run_correct
assert_kernel_only HexagonCage.outside_iff
assert_kernel_only HexagonCage.run_component
assert_kernel_only HexagonCage.run_carbon

-- All unused tetrahedral rays, parented hydrogens and strict contacts.
assert_kernel_only HexagonCage.boat_iff_third
assert_kernel_only HexagonCage.Capped.one_branch
assert_kernel_only HexagonCage.Completion.unique
assert_kernel_only HexagonCage.run_hydrogen
assert_kernel_only HexagonCage.saturated_unique
assert_kernel_only HexagonHydrogen.forced_completion_anchored
assert_kernel_only HexagonHydrogen.forced_completion_labels
assert_kernel_only HexagonHydrogen.first_sharp
assert_kernel_only HexagonHydrogen.second_sharp
assert_kernel_only HexagonHydrogen.strong_cages
assert_kernel_only HexagonHydrogen.Census.six_ring_census
assert_kernel_only HexagonHydrogen.Census.decks_and_bridges

-- The integer enumeration parametrizes a quotient of spatial models.
assert_kernel_only HexagonOrbit.Pose.fits_iff
assert_kernel_only HexagonOrbit.spatial_equiv
assert_kernel_only HexagonOrbit.eighty_eight
assert_kernel_only HexagonOrbit.release_counts

end TetraStereo.Combinatorics
