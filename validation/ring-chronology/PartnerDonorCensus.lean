import PartnerBondFrame

/-! Identify the physical atom behind every potential tetrahedral donor
examined by the near-end compiler on the expanded shared-donor rings. -/
namespace PartnerDonorCensus
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary
open PartnerRingTopology PartnerDepth.Molecules PartnerHydrogenInventory
open PartnerDonorBranches PartnerTetherForks PartnerHalogenSpheres
open private tetraCandidate armWithDonors? EdgeReader from TetraStereo.Engine.RingAlkeneAuxiliary
open private threshold weight_pos local_sum total_after_expansion from PartnerDonorBranches
open private used_formula from PartnerHydrogenInventory
open private count_length below_total single_order from PartnerHydrogenLeaves
open private base_carbon root_inventory from PartnerCopyForks
open private inventory_at_one from PartnerTargetBranches
open private neighbors from PartnerDonorHalogens

private theorem inventory_bounds (m : RawMolecule) (v : Nat) (bound : v < m.atomCount)
    (exactRow : m.WrittenNeighborExact) :
    (m.writtenNeighbors v).length ≤ (inventory m v).length ∧
      (inventory m v).length ≤ m.incidentBondOrderSum v := by
  have ex := WrittenNeighborExact.at m exactRow ⟨v,bound⟩
  have sub : m.writtenNeighbors v ⊆ (inventory m v).map Prod.fst := by
    intro a ha
    have pos : 0 < m.bondOrder v a := (ex.2.2 ⟨a,ex.2.1 _ ha⟩).mp ha
    have ne : v ≠ a := by rintro rfl; simp [bondOrder] at pos
    obtain ⟨k,h,_⟩ := (threshold m v a 0 ne).mp pos
    exact List.mem_map.mpr ⟨_,h,rfl⟩
  have size := (ex.1.subperm sub).length_le
  have weight := List.length_le_sum_of_one_le ((inventory m v).map Prod.snd) (by
    intro k hk; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hk; exact weight_pos he)
  have sum := (local_sum m.bonds v).trans (incidentBondOrderSum_eq_incidentContributionAt_sum m v).symm
  exact ⟨by simpa using size,by simpa [← sum] using weight⟩

private def hyd (n : Nat) (once high : Bool) (v j : Nat) :=
  8*n+35+((counts n once high).take v).sum+j

private theorem hydrogen_neighbor (n : Nat) (once high : Bool) (v j : Nat)
    (old : v < 8*n+35) (slot : j < (counts n once high).getD v 0) :
    let m := molecularGraph n once high
    hyd n once high v j ∈ (m.writtenNeighbors v).filter (fun a => m.atomZAt a == 1) := by
  intro m
  let h := hyd n once high v j
  have fresh : 8*n+35 ≤ h := by dsimp [h,hyd]; omega
  have all := hydrogen_total n once high
  rw [all_counts] at all
  change (counts n once high).sum = _ at all
  have lim := below_total _ _ j ((count_length n once high).symm ▸ old) slot
  have size : m.atomCount = 24*n+85 := expanded_size ..
  have inside : h < m.atomCount := by dsimp [h,hyd]; omega
  have lookup := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le (skeleton n once high) h
    (by rwa [(heavy_counts n once high).1]) inside
  have z : m.atomZAt h = 1 := by
    change (skeleton n once high).withExplicitHydrogens.atomZAt h = 1
    simp [atomZAt,lookup,AtomSpec.aliphatic,Element.atomicNumber]
  have one : m.bondOrder v h = 1 := single_order m v h (by omega) (PartnerHydrogenLeaves.incident n once high v j old slot)
  have ex := WrittenNeighborExact.at m (withExplicitHydrogens_writtenNeighborExact _) ⟨v,by omega⟩
  exact List.mem_filter.mpr ⟨(ex.2.2 ⟨h,inside⟩).mpr (by change 0 < m.bondOrder v h; rw [one]; decide),by simpa only [beq_iff_eq] using z⟩

private theorem exclusion (n : Nat) (once high : Bool) (p : CanonicalBranchNode)
    (yes : tetraCandidate (molecularGraph n once high) p = true) : p.atom = 2 := by
  let m := molecularGraph n once high
  let raw := skeleton n once high
  let v := p.atom
  have props : p.forcedLeaf = false ∧ m.atomZAt v = 6 ∧ (m.writtenNeighbors v).length = 4 ∧
      ((m.writtenNeighbors v).filter (fun a => m.atomZAt a == 1)).length ≤ 1 := by
    simpa [tetraCandidate,and_assoc] using yes
  have inside : v < m.atomCount := by
    by_contra! outside
    have z : m.atomZAt v = 0 := by
      simp only [atomZAt,atomAt?,RingHydrogenCompletion.listGet?_eq_getElem?]
      rw [List.getElem?_eq_none (by exact outside)]
    omega
  have original : v < raw.atomCount := by
    by_contra! fresh
    have lookup := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le raw v fresh inside
    have z : m.atomZAt v = 1 := by
      change raw.withExplicitHydrogens.atomZAt v = 1
      simp [atomZAt,lookup,AtomSpec.aliphatic,Element.atomicNumber]
    omega
  have bounds := inventory_bounds m v inside (withExplicitHydrogens_writtenNeighborExact _)
  by_cases core : v < 5
  · have small (a : Nat) (eqv : v = a) (row : (inventory m a).length = 3) : False := by
      rw [← eqv] at row; omega
    change v = 2
    interval_cases v
    · exact False.elim (small 0 rfl (root_inventory n once high).length_eq)
    · exact False.elim (small 1 rfl (inventory_at_one n once high).length_eq)
    · rfl
    · exact False.elim (small 3 rfl (fork_inventory_exact n once high false).length_eq)
    · exact False.elim (small 4 rfl (fork_inventory_exact n once high true).length_eq)
  have used : raw.incidentBondOrderSum v ≤ 2 := by
    rw [show raw.incidentBondOrderSum v = _ from used_formula n once high v]
    simp only [writtenValence,if_neg core]; split_ifs <;> omega
  have total : m.incidentBondOrderSum v = raw.incidentBondOrderSum v + raw.hydrogenCountAt v :=
    total_after_expansion raw v original
  have schedule := congrArg (fun xs : List Nat => xs[v]?) (all_counts n once high)
  have count : raw.hydrogenCountAt v = (counts n once high).getD v 0 := by
    change ((List.range raw.atomCount).map raw.hydrogenCountAt)[v]? = (counts n once high)[v]? at schedule
    simp [original] at schedule
    simp [List.getD_eq_getElem?_getD,← schedule]
  have old : v < 8*n+35 := by rwa [← (heavy_counts n once high).1]
  have two : [hyd n once high v 0,hyd n once high v 1].Subperm
      ((m.writtenNeighbors v).filter (fun a => m.atomZAt a == 1)) := by
    apply List.Nodup.subperm (by simp [hyd])
    intro a ha
    rcases List.mem_cons.mp ha with rfl|tail
    · exact hydrogen_neighbor n once high v 0 old (by omega)
    · have eq := List.mem_singleton.mp tail
      exact eq ▸ hydrogen_neighbor n once high v 1 old (by omega)
  have atLeast : 2 ≤ ((m.writtenNeighbors v).filter (fun a => m.atomZAt a == 1)).length := two.length_le
  omega

/-- The compiler's tetrahedral candidate test accepts exactly real visits to
atom 2, including when the input occurrence is supplied independently. -/
theorem unique_donor (n : Nat) (once high : Bool) (p : CanonicalBranchNode) :
    tetraCandidate (molecularGraph n once high) p = true ↔ p.provenance = .realAtom ∧ p.atom = 2 := by
  constructor
  · intro h
    refine ⟨?_,exclusion n once high p h⟩
    cases t : p.provenance <;> simp_all [tetraCandidate,CanonicalBranchNode.forcedLeaf]
  · rintro ⟨real,site⟩
    let m := molecularGraph n once high
    have perm := (neighbors n once high false).1
    have carbon (a : Nat) (b : a < alkeneArm n) : m.atomZAt a = 6 := base_carbon n once high b
    have c₁ := carbon (incoming n false) (by dsimp [incoming,start,alkeneArm]; omega)
    have c₂ := carbon (incoming n true) (by dsimp [incoming,start,alkeneArm]; omega)
    have c₃ := carbon (tether n) (by dsimp [tether,alkeneArm]; omega)
    have cz := carbon 2 (by dsimp [alkeneArm]; omega)
    have len : (m.writtenNeighbors 2).length = 4 := perm.length_eq
    have hydCount := (perm.filter (fun a => m.atomZAt a == 1)).length_eq
    change tetraCandidate m p = true
    simp [tetraCandidate,CanonicalBranchNode.forcedLeaf,real,site,cz,len]
    rw [hydCount]
    simp [donorSites,c₁,c₂,c₃]
    exact List.filter_sublist.length_le

/-- Every occurrence in the production arm donor list has the same physical
identity. Counting occurrences is a separate statement. -/
theorem arm_donors {n once high a root xs ds} (edge : EdgeReader)
    (read : armWithDonors? (molecularGraph n once high) edge a root = some (xs,ds)) :
    ∀ e ∈ ds, e.2.provenance = .realAtom ∧ e.2.atom = 2 := by
  unfold armWithDonors? at read
  obtain ⟨k,_,out⟩ := Option.bind_eq_some_iff.mp read
  cases out
  intro e he
  exact (unique_donor ..).mp (List.mem_filter.mp he).2

end PartnerDonorCensus
assert_kernel_only PartnerDonorCensus.unique_donor
assert_kernel_only PartnerDonorCensus.arm_donors
