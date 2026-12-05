import PartnerCutSpheres

namespace PartnerHalogenSpheres
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid
open PartnerRingTopology PartnerTetherForks PartnerDonorBranches PartnerDepth.Molecules RawRingClosure
open private source children comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private realStep from TetraStereo.Engine.RingEndocyclicCoreCut
open private bound path_chain open_piece from PartnerRingTopology
open private to_fork from PartnerTetherForks
open private follow_append from TetraStereo.Engine.RingRawForkExchange
open PartnerCutSpheres

def alkeneArm (n : Nat) := 7+4*(n+4)
private def haloPath (n base : Nat) := List.range' base (n+2)
private def donorPath (n : Nat) (right : Bool) := arm n right ++ [2]
private def throughTether (n : Nat) := span n ++ [3,4] ++ haloPath n (haloArm n)

private theorem chain_halo (n : Nat) (once high : Bool) (p base : Nat)
    (present : (⟨p,base,n+1,none⟩ : Segment) ∈ segments n) :
    (p :: haloPath n base).IsChain (Linked (molecularGraph n once high)) := by
  apply path_chain
  intro e he
  apply (skeleton n once high).withExplicitHydrogens_oldBond_mem
  rw [heavy_bonds]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,present,by simpa [haloPath,open_piece] using he⟩)

private theorem reach_halogen (n : Nat) (once high : Bool) {t} (root : comparisonRoot? (molecularGraph n once high) 0 = some t)
    (core policy) (pref : List Nat) (base : Nat)
    (simple : (0 :: pref ++ haloPath n base).Nodup)
    (edges : (0 :: pref ++ haloPath n base).IsChain (Linked (molecularGraph n once high))) :
    ∃ endCursor, RingTwoSidedDonors.follow? (pref ++ haloPath n base)
      ⟨RingCoreCopies.project core policy t,none⟩ = some endCursor ∧
      (source endCursor.tree).atom = base+(n+1) ∧ (source endCursor.tree).provenance = .realAtom := by
  have inside := bound n once high
  have raw := real_itinerary _ 0 _ inside simple edges
  obtain ⟨c,run,eq,_,_⟩ := PartnerProjectedPaths.projected_walk (PartnerRootTotal.admitted ..) inside root core policy _ raw
  have splitPath : haloPath n base = List.range' base (n+1) ++ [base+(n+1)] := List.range'_1_concat
  exact ⟨c,run,by simp [eq,splitPath,List.foldl_append,realStep],by simp [eq,splitPath,List.foldl_append,realStep]⟩

private theorem labels_at (n : Nat) {z : Nat → Nat} {base x y : Nat}
    (block : (List.range' base (2*n+6)).map z = labels n x y) : z (base+(n+1)) = x := by
  have atEnd := congrArg (fun l : List Nat => l[n+1]?) block
  simpa [labels,List.getElem?_append_right,List.getElem?_map,List.getElem?_range',show n+1 < 2*n+6 by omega] using atEnd

/-- The two real halogens lie at the same exact depth in the incoming and
tether components of the production donor traversal, for every copy projection. -/
theorem paired_sphere (n : Nat) (once high right : Bool) {t}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t) (core policy) :
    let m := molecularGraph n once high
    let v := RingCoreCopies.project core policy t
    ∃ (donor : Cursor) (back out : CanonicalSourceTree) (a b : CanonicalBranchNode),
      RingTwoSidedDonors.follow? (donorPath n right) ⟨v,none⟩ = some donor ∧
      donor.back = some back ∧ (source back).atom = incoming n right ∧
      out ∈ children donor.tree ∧ (source out).atom = tether n ∧
      AtDepth back (2*n+7) a ∧ AtDepth out (2*n+7) b ∧
      a.provenance = .realAtom ∧ b.provenance = .realAtom ∧
      a.atom = alkeneArm n+(n+1) ∧ b.atom = haloArm n+(n+1) ∧
      m.atomZAt a.atom = (if high then 35 else 9) ∧ m.atomZAt b.atom = 17 := by
  intro m v
  let startCursor : Cursor := ⟨v,none⟩
  have incomingEdges : (0 :: [1] ++ haloPath n (alkeneArm n)).IsChain (Linked m) := by
    apply List.isChain_cons_cons.mpr
    refine ⟨⟨⟨0,1,.double⟩,(skeleton n once high).withExplicitHydrogens_oldBond_mem _
      (by simp [skeleton]),by decide⟩,chain_halo n once high 1 _ (by simp [segments,alkeneArm])⟩
  have incomingND : (0 :: [1] ++ haloPath n (alkeneArm n)).Nodup := by
    simp [haloPath,alkeneArm,List.mem_range'_1,List.nodup_range']; omega
  obtain ⟨other,across,aid,areal⟩ := reach_halogen n once high built core policy [1] _ incomingND incomingEdges
  have outgoingEdges : (0 :: (itinerary n right ++ [4]) ++ haloPath n (haloArm n)).IsChain (Linked m) := by
    simpa only [List.cons_append,List.append_assoc,List.singleton_append] using
      (List.isChain_cons_split (R := Linked m) (a := 0) (l₁ := itinerary n right) (c := 4)
        (l₂ := haloPath n (haloArm n))).mpr ⟨to_fork n once high right,
          chain_halo n once high 4 _ (by simp [segments,haloArm])⟩
  have outgoingND : (0 :: (itinerary n right ++ [4]) ++ haloPath n (haloArm n)).Nodup := by
    cases right <;> simp [itinerary,arm,start,span,tether,haloPath,haloArm,List.nodup_append,List.nodup_range',List.mem_range'_1] <;> grind
  obtain ⟨remote,whole,bid,breal⟩ := reach_halogen n once high built core policy _ _ outgoingND outgoingEdges
  have donorRead := (donor_children n once high right).1
  obtain ⟨donor,run,src,_,parent⟩ := PartnerProjectedPaths.projected_walk (PartnerRootTotal.admitted ..)
    (bound n once high) built core policy _ donorRead
  change RingTwoSidedDonors.follow? (donorPath n right) startCursor = some donor at run
  obtain ⟨parentTree,parentEq,parentID,_⟩ := parent (by simp)
  have pathSplit : donorPath n right = start n right :: (List.range' (start n right+1) (n+3) ++ [2]) := rfl
  have diff : start n right ≠ 1 := by cases right <;> simp [start]; omega
  obtain ⟨back,backEq,left⟩ := incoming_depth diff (pathSplit ▸ run) across
  have prep : (itinerary n right ++ [4]) ++ haloPath n (haloArm n) = donorPath n right ++ throughTether n := by
    simp [itinerary,donorPath,throughTether,List.append_assoc]
  rw [prep] at whole
  change RingTwoSidedDonors.follow? _ startCursor = _ at whole
  rw [follow_append,run] at whole
  have second : throughTether n = tether n :: (List.range' (tether n+1) (n+3) ++ [3,4] ++ haloPath n (haloArm n)) := rfl
  obtain ⟨out,om,oid,rightDepth⟩ := outgoing_depth (a := tether n) (by simpa only [Option.bind_some,second] using whole)
  have depthL : (haloPath n (alkeneArm n)).length+1+(List.range' (start n right+1) (n+3) ++ [2]).length = 2*n+7 := by simp [haloPath]; omega
  have depthR : (List.range' (tether n+1) (n+3) ++ [3,4] ++ haloPath n (haloArm n)).length = 2*n+7 := by simp [haloPath]; omega
  change AtDepth back ((haloPath n (alkeneArm n)).length+1+_) _ at left
  rw [depthL] at left
  rw [depthR] at rightDepth
  have labels := arm_elements n once high
  exact ⟨donor,back,out,_,_,run,backEq,(Option.some.inj (backEq.symm.trans parentEq)) ▸ parentID,om,oid,
    left,rightDepth,areal,breal,aid,bid,aid ▸ labels_at n labels.1,bid ▸ labels_at n labels.2⟩

end PartnerHalogenSpheres
assert_kernel_only PartnerHalogenSpheres.paired_sphere
