import PartnerAxisAdmission

/-! All-length public monoalkene admission of the shared-donor dications. -/
namespace PartnerDicationAdmission
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule PartnerDepth.Molecules PartnerRingTopology
open PartnerHydrogenInventory PartnerDonorBranches PartnerTetherForks RingMonoalkeneCopyAudit
open private used_formula coreDegree Block.specs written_blocks endBlocks fill from PartnerHydrogenInventory
open private good from PartnerForkLabels
open private carbon endAtom geom from PartnerDepth
open private base_carbon root_inventory from PartnerCopyForks
open private allocated_shape from PartnerHydrogenLeaves
open private total_after_expansion atSite from PartnerDonorBranches
open private otherEndpoint? from TetraStereo.OneCenter.RawLocalizedChildCopyTransport

private theorem structural (n : Nat) (high : Bool) : (molecularGraph n true high).StereochemicalAdmissible :=
  ⟨PartnerRootTotal.admitted ..,(skeleton n true high).withExplicitHydrogens_writtenNeighborExact⟩

private theorem fork_degree (n : Nat) (high far : Bool) :
    ((molecularGraph n true high).writtenNeighbors (if far then 4 else 3)).length = 3 := by
  let v : Nat := if far then 4 else 3
  let m := molecularGraph n true high
  have adm := structural n high
  have inside : v < m.atomCount := by change v < (molecularGraph n true high).atomCount; rw [expanded_size]; dsimp [v]; split <;> omega
  have written := LocalizedMarkedDetectedFrames.written_perm_incident m adm.1.1 adm.1.2 adm.2 ⟨v,inside⟩
  have projected : (inventory m v).map Prod.fst = m.canonicalIncidentNeighbors v := by
    simp only [inventory,canonicalIncidentNeighbors,List.map_filterMap]
    congr 1
    funext e
    by_cases s : e.source = v <;> by_cases t : e.target = v <;> simp_all [atSite,otherEndpoint?]
  change (m.writtenNeighbors v).length = 3
  rw [written.length_eq,← projected,List.length_map,(fork_inventory_exact n true high far).length_eq]
  cases far <;> rfl

private def rowOK (a : AtomSpec) (degree valence : Nat) : Bool :=
  !a.aromatic && a.isotope?.isNone && a.explicitHydrogens == 0 &&
    match a.element with
    | .C => (a.charge == 0 && valence == 4) || (a.charge == 1 && degree == 3 && valence == 3)
    | .O => a.charge == 0 && valence == 2
    | .H | .F | .Cl | .Br | .I => a.charge == 0 && valence == 1
    | _ => false

/-- Every physical index in a block satisfies the indexed predicate. -/
private def Rows (P : Nat → Block → Prop) : Nat → List Block → Prop
  | _,[] => True
  | base,r::rs => (∀ j < r.count, P (base+j) r) ∧ Rows P (base+r.count) rs

private theorem lookup {P : Nat → Block → Prop} (rs : List Block) (base i : Nat)
    (allRows : Rows P base rs) (hi : i < (rs.flatMap Block.specs).length) :
    ∃ r ∈ rs, (rs.flatMap Block.specs)[i]? = some r.atom ∧ P (base+i) r := by
  induction rs generalizing base i with
  | nil => simp at hi
  | cons r rs ih =>
    obtain ⟨here,later⟩ := allRows
    by_cases before : i < r.count
    · refine ⟨r,by simp,?_,here i before⟩
      simp [Block.specs,List.getElem?_append_left,before]
    · have tail : i-r.count < (rs.flatMap Block.specs).length := by
        simp only [List.flatMap_cons,List.length_append,Block.specs,List.length_replicate] at hi
        change i-r.count < (rs.flatMap Block.specs).length
        omega
      obtain ⟨s,hs,atS,prop⟩ := ih (base+r.count) (i-r.count) later tail
      refine ⟨s,List.mem_cons_of_mem _ hs,?_,?_⟩
      · rw [List.flatMap_cons,List.getElem?_append_right (by simpa [Block.specs] using Nat.le_of_not_gt before)]
        simpa only [Block.specs,List.length_replicate] using atS
      · rwa [show base+i = base+r.count+(i-r.count) by omega]

private theorem heavy_rows (n : Nat) (high : Bool) :
    Rows (fun i r => writtenValence n true i = r.used ∧ (r.atom.charge = 1 → i=3 ∨ i=4))
      0 (blocks n true high) := by
  cases high <;>
    simp only [blocks,endBlocks,List.cons_append,List.nil_append,Rows,and_true] <;>
    split_ands <;> intro j hj <;>
    simp [writtenValence,coreDegree,carbon,endAtom,AtomSpec.aliphatic] <;> split_ifs <;> omega

private theorem row_chemistry (n : Nat) (high : Bool) :
    ∀ r ∈ blocks n true high, ∀ deg : Nat, (r.atom.charge = 1 → deg=3) →
      rowOK (materializedAtomSpec r.atom) deg (r.used + fill r.atom r.used) = true := by
  cases high <;>
    simp [blocks,endBlocks,carbon,endAtom,rowOK,fill,materializedAtomSpec,AtomSpec.aliphatic,
      AtomSpec.explicitHydrogens,defaultValences,elementDefaultValences]

private theorem atom_check (n : Nat) (high : Bool) (i : Nat)
    (inside : i < (molecularGraph n true high).atomCount) :
    let m := molecularGraph n true high
    rowOK m.atoms[i] (m.writtenNeighbors i).length (m.incidentBondOrderSum i) = true := by
  let raw := skeleton n true high
  let m := molecularGraph n true high
  let a := m.atoms[i]
  have look : m.atomAt? i = some a := by simp [atomAt?,listGet?_eq_getElem?,a]
  change rowOK a _ _ = true
  by_cases old : i < raw.atomCount
  · have layout : raw.atoms = (blocks n true high).flatMap Block.specs := written_blocks ..
    have hi : i < ((blocks n true high).flatMap Block.specs).length := by rw [← layout]; exact old
    obtain ⟨r,hr,mem,used,charge⟩ := lookup _ 0 i (heavy_rows n high) hi
    have original : raw.atomAt? i = some r.atom := by simp only [atomAt?,listGet?_eq_getElem?,layout,mem]
    have atom : a = materializedAtomSpec r.atom := Option.some.inj (look.symm.trans (raw.withExplicitHydrogens_atomAt?_of_lt _ _ original))
    have val : raw.incidentBondOrderSum i = r.used := (used_formula n true high i).trans (by simpa using used)
    have hcount : raw.hydrogenCountAt i = fill r.atom r.used := by
      simp only [hydrogenCountAt,original,val,fill]
      cases r.atom.explicitHydrogens? <;> rfl
    rw [atom,show m.incidentBondOrderSum i = _ from total_after_expansion raw i old,val,hcount]
    apply row_chemistry n high r hr
    intro charged
    rcases (by simpa using charge charged : i=3 ∨ i=4) with rfl|rfl
    · exact fork_degree n high false
    · exact fork_degree n high true
  · have h := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le raw i (by omega) inside
    have atom : a = .aliphatic .H := Option.some.inj (look.symm.trans h)
    let st := (List.range raw.atomCount).foldl (withExplicitHydrogensStep raw) (initialHydrogenExpansionState raw)
    have fresh : st.toRawMolecule.atomAt? i = some (.aliphatic .H) := by
      simpa only [atomAt?,withExplicitHydrogens_atoms_eq_fold,st] using h
    have one := ((RawHydrogenExpansionClosure.withExplicitHydrogens_materializedValenceInvariant raw
      (good n true high)).freshAtom i _ (by omega) fresh).2
    have val : m.incidentBondOrderSum i = 1 := by
      change raw.withExplicitHydrogens.incidentBondOrderSum i = 1
      simpa only [incidentBondOrderSum,withExplicitHydrogens_bonds_eq_fold] using one
    rw [atom,val]; rfl

private theorem bond_check (n : Nat) (high : Bool) (e : RawBond)
    (he : e ∈ (molecularGraph n true high).bonds) :
    (e.kind == .single || (e.kind == .double && RingCoreCopies.joins [(0,1)] e.source e.target)) = true := by
  rcases List.mem_append.mp ((family_bonds n true high).mem_iff.mp he) with old|fresh
  · rw [heavy_bonds,List.mem_append] at old
    rcases old with first|rest
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
      rcases first with rfl|rfl <;> rfl
    · obtain ⟨s,_,mem⟩ := List.mem_flatMap.mp rest
      rcases e with ⟨a,b,k⟩
      simp [((in_segment s a b k).mp mem).1]
  · simp [(allocated_shape _ _ _ fresh).2]

/-- Both dications satisfy every production admission test for every size. -/
theorem admitted (n : Nat) (high : Bool) : supported (molecularGraph n true high) 0 1 = true := by
  let m := molecularGraph n true high
  have carb {v : Nat} (hv : v ≤ 1) : m.atomZAt v = 6 :=
    base_carbon n true high (by unfold PartnerHalogenSpheres.alkeneArm; omega)
  have inv : (inventory m 0).Perm [(1,2),(start n false,1),(start n true,1)] := root_inventory ..
  have piBond : m.bondOrder 0 1 = 2 := by
    apply local_order m 0 1 2 (by decide) (inv.mem_iff.mpr (by simp))
    intro w hw; have := inv.mem_iff.mp hw; simp [start] at this; omega
  have rows : m.atoms.zipIdx.all (fun (a,i) => rowOK a (m.writtenNeighbors i).length (m.incidentBondOrderSum i)) = true := by
    apply List.all_eq_true.mpr
    apply (List.forall_mem_zipIdx' (l := m.atoms) (p := fun z =>
      rowOK z.1 (m.writtenNeighbors z.2).length (m.incidentBondOrderSum z.2) = true)).mpr
    exact fun i hi => atom_check n high i hi
  unfold supported
  simp only [Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨m.stereochemicalAdmissible?_eq_true_iff.mpr (structural ..),carb (by decide)⟩,
    carb (by decide)⟩,piBond⟩,List.all_eq_true.mpr (bond_check n high)⟩,rows⟩,PartnerAxisAdmission.exocyclic ..⟩

/-- Measure the one physical donor tetrahedron and alkene face of the Br placement.
Their atom indices and the expanded packet length are explicit functions of n. -/
def brRead (n : Nat) (g : SpatialConfiguration) : Option StereoOutcome := do
  guard (g.positions.length == 24*n+85)
  let coords := fun i : Nat => g.positions[i]?
  let hand ← LocalizedGenericMarkedRecalculation.readback? coords (PartnerFourRayOrder.atomOrder n false true)
  let face ← (PartnerBondFrame.axis n).measure coords
  return .enantiomorphicDoubleBond (if (hand == .R) == face then .seqCis else .seqTrans)

/-- On every coordinate packet the public result is the explicit geometric
read for Br and undefined for F. Missing or degenerate measurements propagate. -/
theorem public_geometry (n : Nat) (high : Bool) (g : SpatialConfiguration) :
    RingMonoalkeneCopyAudit.stereoFromRaw? (molecularGraph n true high) g 0 1 =
      if high then brRead n g else none := by
  cases high
  · exact PartnerPolicyCertificate.dication_fluorine n g
  · rw [PartnerPolicyCertificate.public_fallback,PartnerPolicyCertificate.dication_prior]
    simp only [Option.orElse_none,admitted,Bool.and_true,beq_self_eq_true]
    rw [PartnerCoordinateWitness.run,PartnerCompiledOrder.readback,PartnerBondFrame.parity,PartnerDonorHand.frame]
    by_cases len : g.positions.length = 24*n+85 <;>
      simp [brRead,guard,expanded_size,len,PartnerFourRayOrder.incomingWins]

/-- On the saved coordinates the public copy-audit reader assigns seqTrans exactly
when Br is on the direct variable arm, at every length of the dication. -/
theorem public_descriptor (n : Nat) (high : Bool) :
    let m := molecularGraph n true high
    RingMonoalkeneCopyAudit.stereoFromRaw? m (geom m n) 0 1 =
      if high then some (.enantiomorphicDoubleBond .seqTrans) else none := by
  simpa [admitted] using PartnerPolicyCertificate.dication_public n high

end PartnerDicationAdmission
assert_kernel_only PartnerDicationAdmission.admitted
assert_kernel_only PartnerDicationAdmission.public_descriptor
assert_kernel_only PartnerDicationAdmission.public_geometry
