import SaturatedCarbonProfiles

/-! Compare two saturated ring directions directly from their closure
sizes. At a spiro carbon this compares rays from different rings. -/
namespace SpiroRingSizes
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand
open SaturatedRingRay PartnerSortedContexts PartnerCorridorOrders OpeningPriorityCertificate
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Ties persist at every sphere for equal cycle sizes. Otherwise the
larger ring wins at the sphere after the size of the smaller ring. -/
theorem compare_cycles {m : RawMolecule} {root} (ad : m.Admissible) (a b : Cycle m root) :
    ∃ t u v, RingCoreCopies.occurrenceTree? m.withExplicitHydrogens (m.withExplicitHydrogens.atomCount+2)
      (canonicalCenterRoot root) = some t ∧ u ∈ children t ∧ v ∈ children t ∧
      (source u).atom = a.middle.headD a.penultimate ∧ (source v).atom = b.middle.headD b.penultimate ∧
      ∀ d, compareTable (nuclear m.withExplicitHydrogens d (forwardTree u))
        (nuclear m.withExplicitHydrogens d (forwardTree v)) =
        if d+1 ≤ min a.size b.size then .eq else compare a.size b.size := by
  obtain ⟨t,u,v,built,um,vm,ua,va,read⟩ := SaturatedCarbonProfiles.physical ad
    (listGet?_eq_some_implies_lt _ _ _ a.rootCarbon) (.ring a) (.ring b)
  refine ⟨t,u,v,built,um,vm,ua,va,?_⟩
  intro d
  rw [read d true,SaturatedCarbonProfiles.order]
  change (if d ≤ min (a.size-1) (b.size-1) then .eq
    else if a.size-1 = b.size-1 then Ordering.eq else compare (a.size-1) (b.size-1)) = _
  have amin : 3 ≤ a.size := by simp [Cycle.size]
  have bmin : 3 ≤ b.size := by simp [Cycle.size]
  have early : d ≤ min (a.size-1) (b.size-1) ↔ d+1 ≤ min a.size b.size := by simp only [le_min_iff]; omega
  have ord : compare (a.size-1) (b.size-1) = compare a.size b.size := by
    rcases lt_trichotomy a.size b.size with h|h|h
    · rw [compare_lt_iff_lt.mpr h,compare_lt_iff_lt.mpr (show a.size-1 < b.size-1 by omega)]
    · simp [h]
    · rw [compare_gt_iff_gt.mpr h,compare_gt_iff_gt.mpr (show a.size-1 > b.size-1 by omega)]
  simp only [early,ord]
  split
  · rfl
  · split
    next eq => exact (compare_eq_iff_eq.mpr (show a.size = b.size by omega)).symm
    next => rfl

end SpiroRingSizes
assert_kernel_only SpiroRingSizes.compare_cycles
