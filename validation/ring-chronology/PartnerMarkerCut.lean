import PartnerDonorHalogens

/-! The alkene partner and its two arms form a region with one entry edge
on the full written molecular graph, including all attached hydrogens. -/
namespace PartnerMarkerCut
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerRingTopology PartnerHydrogenInventory PartnerDepth.Molecules PartnerHalogenSpheres PartnerTetherForks
open private allocated_shape count_length target_singleton from PartnerHydrogenLeaves
open private source_bounds from PartnerHydrogenChildren
open private baseAtoms carbon from PartnerDepth
open private expanded_block from PartnerRingTopology

private def inner (n a : Nat) := a = 1 ∨ alkeneArm n ≤ a ∧ a < haloArm n

/-- The region beyond 0–1 includes hydrogens whose owner lies in that region. -/
def Beyond (n : Nat) (once high : Bool) (a : Nat) :=
  inner n a ∨ ∃ e ∈ allocated 0 (8*n+35) (counts n once high), e.target = a ∧ inner n e.source

private theorem heavy_side (n : Nat) (once high : Bool) {a} (old : a < 8*n+35) :
    Beyond n once high a ↔ inner n a := by
  refine ⟨?_,Or.inl⟩
  rintro (hi|⟨e,he,rfl,_⟩)
  · exact hi
  · have h : e.target ∈ (allocated 0 (8*n+35) (counts n once high)).map RawBond.target := List.mem_map.mpr ⟨e,he,rfl⟩
    rw [allocated_targets,List.mem_range'_1] at h
    omega

private theorem heavy_cross (n : Nat) (once high : Bool) (e : RawBond) (he : e ∈ (skeleton n once high).bonds) :
    (inner n e.source ↔ inner n e.target) ∨ (e.source = 0 ∧ e.target = 1) := by
  obtain ⟨a,b,k⟩ := e
  rw [heavy_bonds] at he
  simp only [segments,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.flatMap_cons,
    List.flatMap_nil,in_segment,RawBond.mk.injEq,Option.some.injEq,reduceCtorEq] at he
  change ((a=1 ∨ 7+4*(n+4) ≤ a ∧ a < 7+4*(n+4)+2*n+6) ↔
    (b=1 ∨ 7+4*(n+4) ≤ b ∧ b < 7+4*(n+4)+2*n+6)) ∨ (a=0 ∧ b=1)
  rcases he with h|h|h|h|h|h|h|h|h <;> grind

theorem bridge (n : Nat) (once high : Bool) (e : RawBond) (he : e ∈ (molecularGraph n once high).bonds) :
    (Beyond n once high e.source ↔ Beyond n once high e.target) ∨ (e.source = 0 ∧ e.target = 1) := by
  have perm := family_bonds n once high
  rcases List.mem_append.mp (perm.mem_iff.mp he) with heavy|hydrogen
  · obtain ⟨ha,hb⟩ := source_bounds _ _ _ _ heavy
    rw [heavy_side _ _ _ ha,heavy_side _ _ _ hb]
    exact heavy_cross _ _ _ _ heavy
  · let hs := allocated 0 (8*n+35) (counts n once high)
    have nd : (hs.map RawBond.target).Nodup := by dsimp only [hs]; rw [allocated_targets]; exact List.nodup_range' 1
    have src := (allocated_shape _ _ _ hydrogen).1
    rw [count_length] at src
    have target : e.target ∈ hs.map RawBond.target := List.mem_map.mpr ⟨_,hydrogen,rfl⟩
    dsimp only [hs] at target
    rw [allocated_targets,List.mem_range'_1] at target
    left
    rw [heavy_side _ _ _ (by omega : e.source < 8*n+35)]
    refine ⟨fun h => Or.inr ⟨e,hydrogen,rfl,h⟩,?_⟩
    rintro (hi|⟨b,hb,same,inside⟩)
    · unfold inner at hi
      dsimp [haloArm] at hi
      omega
    · exact (List.inj_on_of_nodup_map nd hb hydrogen same) ▸ inside

theorem outside_tether (n : Nat) (once high : Bool) : ¬ Beyond n once high (PartnerDonorBranches.tether n) := by
  rw [heavy_side _ _ _ (by dsimp [PartnerDonorBranches.tether]; omega)]
  dsimp [inner,PartnerDonorBranches.tether,alkeneArm,haloArm]
  omega

/-- F and Br occur exclusively on the protected side, even after explicit
hydrogen expansion and in either charge state. -/
theorem marker_inside (n : Nat) (once high : Bool) (i : Nat)
    (label : (molecularGraph n once high).atomZAt i = 9 ∨ (molecularGraph n once high).atomZAt i = 35) :
    Beyond n once high i := by
  let raw := skeleton n once high
  let m := molecularGraph n once high
  change m.atomZAt i = 9 ∨ m.atomZAt i = 35 at label
  have baseLen : (baseAtoms n once).length = alkeneArm n := by cases once <;> simp [baseAtoms,alkeneArm]
  by_cases left : i < alkeneArm n
  · obtain ⟨a,look⟩ := listGet?_exists_of_lt (baseAtoms n once) i (baseLen ▸ left)
    have spec : raw.atomAt? i = some a := by
      simpa only [raw,skeleton,atomAt?,listGet?_eq_getElem?,List.append_assoc,
        List.getElem?_append_left (baseLen ▸ left)] using look
    have elem : a.element = .C := by
      rw [listGet?_eq_getElem?] at look
      cases once <;> simp only [baseAtoms,Bool.false_eq_true,if_false,if_true,List.getElem?_set] at look
      all_goals (try split_ifs at look) <;> simp_all [carbon,AtomSpec.aliphatic,alkeneArm]
      all_goals subst a; rfl
    have after := raw.withExplicitHydrogens_atomAt?_of_lt _ _ spec
    have six : m.atomZAt i = 6 := by change raw.withExplicitHydrogens.atomZAt i = 6; simp [atomZAt,after,materializedAtomSpec,elem,Element.atomicNumber]
    omega
  by_cases middle : i < haloArm n
  · exact Or.inl (Or.inr ⟨by omega,middle⟩)
  by_cases old : i < 8*n+35
  · have elems := (arm_elements n once high).2
    have listed : i ∈ List.range' (haloArm n) (2*n+6) := List.mem_range'_1.mpr ⟨by omega,by dsimp [haloArm]; omega⟩
    have val : m.atomZAt i ∈ labels n 17 17 := elems ▸ List.mem_map.mpr ⟨i,listed,rfl⟩
    simp [labels] at val
    grind
  by_cases valid : i < m.atomCount
  · have atom := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le raw i
      (by change (skeleton n once high).atomCount ≤ i; rw [(heavy_counts ..).1]; omega) valid
    have one : m.atomZAt i = 1 := by change raw.withExplicitHydrogens.atomZAt i = 1; simp [atomZAt,atom,AtomSpec.aliphatic,Element.atomicNumber]
    omega
  · have atom : m.atomAt? i = none := by simp [atomAt?,listGet?_eq_getElem?,List.getElem?_eq_none (Nat.le_of_not_gt valid : m.atoms.length ≤ i)]
    simp [atomZAt,atom] at label

end PartnerMarkerCut
assert_kernel_only PartnerMarkerCut.bridge
assert_kernel_only PartnerMarkerCut.marker_inside
