import SaturatedCarbonProfiles

/-! Rule 1a switches at the ring size when a plain saturated ring path
returns to the donor and competes with a straight alkyl group. -/
namespace SaturatedRingAlkylOrder
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open PartnerCorridorOrders PartnerSortedContexts MethyleneOpening OpeningPriorityCertificate
open AlkylGraphPath SaturatedRingRay
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
/-- At full resolution a ring of size R wins for chain lengths below
R, and loses for lengths at least R. The first differing sphere is
min(R,chain length)+1, including the equality boundary. -/
theorem ring_against_chain {m : RawMolecule} {root} (ad : m.Admissible) (ring : Cycle m root) (alkyl : Arm m root) :
    ∃ t r a, RingCoreCopies.occurrenceTree? m.withExplicitHydrogens (m.withExplicitHydrogens.atomCount+2)
      (canonicalCenterRoot root) = some t ∧ r ∈ children t ∧ a ∈ children t ∧
      (source r).atom = ring.middle.headD ring.penultimate ∧ (source a).atom = alkyl.spacers.headD alkyl.tip ∧
      ∀ d, compareTable (nuclear m.withExplicitHydrogens d (forwardTree r))
                        (nuclear m.withExplicitHydrogens d (forwardTree a)) =
        if d+1 ≤ min ring.size (alkyl.spacers.length+1) then .eq
        else if alkyl.spacers.length+1 < ring.size then .gt else .lt := by
  obtain ⟨t,r,a,built,rm,am,ra,aa,read⟩ := SaturatedCarbonProfiles.physical ad
    (listGet?_eq_some_implies_lt _ _ _ ring.rootCarbon) (.ring ring) (.chain alkyl)
  refine ⟨t,r,a,built,rm,am,ra,aa,?_⟩
  intro d
  rw [read d true,SaturatedCarbonProfiles.order]
  change (if d ≤ min (ring.size-1) alkyl.spacers.length then .eq
    else if ring.size-1 = alkyl.spacers.length then Ordering.lt else compare (ring.size-1) alkyl.spacers.length) = _
  have size : 3 ≤ ring.size := by simp [Cycle.size]
  have early : d ≤ min (ring.size-1) alkyl.spacers.length ↔ d+1 ≤ min ring.size (alkyl.spacers.length+1) := by
    simp only [le_min_iff]; omega
  have wins : alkyl.spacers.length < ring.size-1 ↔ alkyl.spacers.length+1 < ring.size := by omega
  simp only [early]
  split
  · rfl
  · rcases lt_trichotomy (ring.size-1) alkyl.spacers.length with lt|eq|gt
    · rw [if_neg lt.ne,compare_lt_iff_lt.mpr lt,if_neg (by omega)]
    · rw [if_pos eq,if_neg (by omega)]
    · rw [if_neg gt.ne',compare_gt_iff_gt.mpr gt,if_pos (wins.mp gt)]

end SaturatedRingAlkylOrder
assert_kernel_only SaturatedRingAlkylOrder.ring_against_chain
