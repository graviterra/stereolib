import CappedDonorPaths
import OpeningPriorityCertificate

/-! The first two nuclear-charge spheres at the donor-facing methyl cap. -/
namespace CappedMethylObservation
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule PartnerHydrogenInventory
open CappedBondInventory CappedDicationGraph CappedDonorPaths OpeningPriorityCertificate
open private keep single size_core from CappedBondInventory
open private touches seeds seeds_incident canonical_single from PartnerHydrogenLeaves
open private child expand realStep from TetraStereo.Engine.RingEndocyclicCoreCut
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private forward_children from PartnerNuclearLayers
open private stack singleton from TetraStereo.Engine.RingRationalLigand
open private stack_perm from PartnerCopyCorridor
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private tree_root followed from TetraStereo.Engine.RingRawForkExchange
open private old_admit from CappedDicationGraph

def firstH (m : RawMolecule) := m.atomCount+2+(schedule m).sum+3

private theorem cap_bonds {m : RawMolecule} {a b} (ad : m.Admissible) (edge : single a b ∈ m.bonds) :
    let k := m.atomCount
    let h := firstH m
    ((RingOpeningDonor.cutAndCap m a b).bonds.filter (touches (k+1))).Perm
      [single b (k+1),single (k+1) h,single (k+1) (h+1),single (k+1) (h+2)] := by
  intro k h
  have both := ad.1 _ edge
  change a < k ∧ b < k ∧ a ≠ b at both
  have skip (i : Nat) : embed k i ≠ k+1 := by unfold embed; split <;> omega
  let old := (m.withExplicitHydrogens.bonds.filter (keep a b)).map (relabel (embed k))
  have clean : old.filter (touches (k+1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    simp [relabel,touches,skip]
  have p := (expanded_edit ad edge).filter (touches (k+1))
  let f := k+2+(schedule m).sum
  change List.Perm _ (((old ++ [single a k,single b (k+1)] ++ batch k f 3 ++ batch (k+1) (f+3) 3)).filter _) at p
  have far : (batch k f 3).filter (touches (k+1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    simp [touches,show f+i ≠ k+1 by dsimp [f]; omega]
  simp only [List.filter_append,clean,far,List.nil_append,List.append_nil] at p
  have whole : (batch (k+1) (f+3) 3).filter (touches (k+1)) = batch (k+1) (f+3) 3 := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    simp [touches]
  rw [whole] at p
  simpa [List.filter_cons,touches,batch,List.range_succ,show a ≠ k+1 by omega,h,firstH,k,f] using p

private theorem cap_children {m : RawMolecule} {a b} (ad : m.Admissible) (edge : single a b ∈ m.bonds)
    (p : CanonicalBranchNode) (atom : p.atom = m.atomCount+1) (parent : p.parent = b)
    (live : p.provenance = .realAtom) :
    let out := RingOpeningDonor.cutAndCap m a b
    ((out.canonicalChildren p).map CanonicalBranchNode.atom).Perm [firstH m,firstH m+1,firstH m+2] := by
  intro out
  let k := m.atomCount+1
  let h := firstH m
  have bounds := ad.1 _ edge
  change a < m.atomCount ∧ b < m.atomCount ∧ a ≠ b at bounds
  have inc := cap_bonds ad edge
  change (out.bonds.filter (touches k)).Perm [single b k,single k h,single k (h+1),single k (h+2)] at inc
  have admitted := PartnerRootTotal.expansion_admissible _ (CappedDicationTree.core_admitted ad edge)
  change out.Admissible at admitted
  have order {x e} (mem : e ∈ [single b k,single k h,single k (h+1),single k (h+2)])
      (joins : RawBond.connects e p.atom x = true) (kind : e.kind = .single) :
      out.canonicalBondOrder p x = 1 := by
    apply canonical_single
    rw [out.bondOrder_eq_kind_of_mem_connects admitted.1 admitted.2
      (List.mem_filter.mp (inc.mem_iff.mpr mem)).1 joins,kind]
    rfl
  change p.atom = k at atom
  have ob : out.canonicalBondOrder p b = 1 := order (List.mem_cons_self) (by simp [RawBond.connects,atom]) rfl
  have oh : out.canonicalBondOrder p h = 1 := order (e := single k h) (by simp) (by simp [RawBond.connects,atom]) rfl
  have oi : out.canonicalBondOrder p (h+1) = 1 := order (e := single k (h+1)) (by simp) (by simp [RawBond.connects,atom]) rfl
  have oj : out.canonicalBondOrder p (h+2) = 1 := order (e := single k (h+2)) (by simp) (by simp [RawBond.connects,atom]) rfl
  have pack := inc.flatMap_right (seeds out p)
  rw [← atom,← seeds_incident] at pack
  have pre : (out.bonds.flatMap (seeds out p)).Perm [(b,0),(h,0),(h+1,0),(h+2,0)] := by
    simpa [seeds,atom,show b ≠ k by dsimp [k]; omega,ob,oh,oi,oj,List.range_succ] using pack
  have copies := pre.erase (b,0)
  rw [expand out p (by simp [CanonicalBranchNode.forcedLeaf,live]),List.map_map]
  change List.Perm ((eraseCanonicalParentCopy p.parent (out.bonds.flatMap (seeds out p))).map Prod.fst) _
  rw [parent,eraseCanonicalParentCopy_eq_erase]
  simpa [h] using copies.map Prod.fst

private theorem two_rows {m : RawMolecule} {gen p t} (tree : RingCoreCopies.occurrenceTree? m gen p = some t)
    {x y z} (three : ((m.canonicalChildren p).map CanonicalBranchNode.atom).Perm [x,y,z])
    (carbon : m.atomZAt p.atom = 6) (one : m.atomZAt x = 1) (two : m.atomZAt y = 1) (threeH : m.atomZAt z = 1) :
    nuclear m 1 (forwardTree t) = [[([],6)],[([0],1),([1],1),([2],1)]] := by
  obtain ⟨q,cs⟩ := t
  have eq : q = p := tree_root tree
  subst q
  have names := congrArg (List.map CanonicalBranchNode.atom) (all_sources tree)
  simp only [children,List.map_map] at names
  have perm := (names ▸ three : (cs.toList.map (CanonicalBranchNode.atom ∘ source)).Perm [x,y,z])
  let key := fun a : Nat => singleton (m.atomZAt a)
  have charge (u : CanonicalSourceTree) : nuclear m 0 (forwardTree u) = key (source u).atom := by cases u; rfl
  simp only [forwardTree,nuclear,forward_children,List.map_map,carbon]
  have rows : (cs.toList.map (nuclear m 0 ∘ forwardTree)).Perm [key x,key y,key z] := by
    simpa only [List.map_map,Function.comp_def,charge,List.map_cons,List.map_nil] using perm.map key
  rw [stack_perm rows]
  simp only [key,one,two,threeH]
  rfl

/-- Two atomic-number spheres in any successfully materialized subtree at
the second cap, entered from its old attachment atom. -/
theorem methyl {m : RawMolecule} {a b} (ad : m.Admissible) (edge : single a b ∈ m.bonds)
    {p gen t} (tree : RingCoreCopies.occurrenceTree? (RingOpeningDonor.cutAndCap m a b) gen p = some t)
    (atom : p.atom = m.atomCount+1) (parent : p.parent = b) (live : p.provenance = .realAtom) :
    nuclear (RingOpeningDonor.cutAndCap m a b) 1 (forwardTree t) = [[([],6)],[([0],1),([1],1),([2],1)]] := by
  let c := core m a b
  have look : c.atomAt? (m.atomCount+1) = some (.aliphatic .C) := by simp [c,core,atomAt?,listGet?_eq_getElem?,atomCount]
  have after := c.withExplicitHydrogens_atomAt?_of_lt _ _ look
  have carbon : c.withExplicitHydrogens.atomZAt p.atom = 6 := by
    simp [atom,atomZAt,after,materializedAtomSpec,AtomSpec.aliphatic,Element.atomicNumber]
  have inc := cap_bonds ad edge
  have hydr {i} (mem : single (m.atomCount+1) i ∈ [single b (m.atomCount+1),single (m.atomCount+1) (firstH m),
      single (m.atomCount+1) (firstH m+1),single (m.atomCount+1) (firstH m+2)]) (lo : m.atomCount+2 ≤ i) :
      c.withExplicitHydrogens.atomZAt i = 1 := by
    have valid := (PartnerRootTotal.expansion_admissible c (CappedDicationTree.core_admitted ad edge)).1 _
      (List.mem_filter.mp (inc.mem_iff.mpr mem)).1
    have bound : i < c.withExplicitHydrogens.atomCount := valid.2.1
    have lookup := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le c i (by simpa [c,size_core] using lo) bound
    simp [atomZAt,lookup,AtomSpec.aliphatic,Element.atomicNumber]
  exact two_rows tree (cap_children ad edge p atom parent live) carbon
    (hydr (by simp) (by unfold firstH; omega)) (hydr (by simp) (by unfold firstH; omega))
    (hydr (by simp) (by unfold firstH; omega))

/-- At every internal arm cut, the donor-rooted reader reaches the methyl
observation after exactly n+3-j spacers, on the same tree used by the compiler. -/
theorem donor_cap (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    let m := opened n high right j
    let xs := capRun n right j ++ [cap n]
    ∃ t c, RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 2) = some t ∧
      RingTwoSidedDonors.follow? xs ⟨t,none⟩ = some c ∧ xs.length = n+4-j.val ∧
      nuclear m 1 (forwardTree c.tree) = [[([],6)],[([0],1),([1],1),([2],1)]] := by
  intro m xs
  obtain ⟨t,c,built,walk,atom,live,_,sub⟩ := (three_rays n high right j).1
  change RingTwoSidedDonors.follow? xs ⟨t,none⟩ = some c at walk
  have len : xs.length = n+4-j.val := by simp [xs,capRun]; omega
  refine ⟨t,c,built,walk,len,?_⟩
  let a := cutAtom n right j
  have splitRun : capRun n right j = (List.range' (a+2) (n+2-j.val)).reverse ++ [a+1] := by
    simp only [capRun,show n+3-j.val = (n+2-j.val)+1 by omega,List.range'_succ,List.reverse_cons]
    rfl
  have atEnd := tree_root (followed xs _ _ _ _ built walk).2
  have parent : (source c.tree).parent = a+1 := by
    rw [atEnd]
    simp [RingRawForkExchange.walk,xs,splitRun,List.foldl_append]
  apply methyl (old_admit n high) (cut_present n high right j) sub _ parent live
  rw [atom,(PartnerRingTopology.heavy_counts ..).1]
  rfl

end CappedMethylObservation
assert_kernel_only CappedMethylObservation.methyl
assert_kernel_only CappedMethylObservation.donor_cap
