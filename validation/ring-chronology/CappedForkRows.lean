import CappedMethylObservation

/-! Transport local bond inventories through an opening and read the two
carbon forks directly on the donor-rooted occurrence tree. -/
namespace CappedForkRows
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule PartnerRingTopology
open PartnerDepth.Molecules CappedBondInventory CappedDicationGraph CappedDonorPaths
open PartnerDonorBranches PartnerHydrogenInventory PartnerHalogenSpheres OpeningPriorityCertificate
open private atSite from PartnerDonorBranches
open private single keep from CappedBondInventory
open private old_admit from CappedDicationGraph
open private root_inventory targetBonds base_carbon from PartnerCopyForks
open private deep_order weighted copies_agree from PartnerTetherForks
open private child from TetraStereo.Engine.RingEndocyclicCoreCut
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private tree_root followed from TetraStereo.Engine.RingRawForkExchange
open private forwardTree source children from TetraStereo.Engine.RingAlkeneAuxiliary
open private forward_children from PartnerNuclearLayers
open private singleton stack from TetraStereo.Engine.RingRationalLigand
open private stack_perm from PartnerCopyCorridor

private def shift (k : Nat) (e : Entry) : Entry := (embed k e.1,e.2)

private theorem records_at (es : List RawBond) {k a b v : Nat}
    (old : v < k) (left : v ≠ a) (right : v ≠ b) :
    (((es.filter (keep a b)).map (relabel (embed k))).filterMap (atSite v)) =
      (es.filterMap (atSite v)).map (shift k) := by
  have atOld (i : Nat) : embed k i = v ↔ i = v := by unfold embed; split <;> omega
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases cut : keep a b e = true
    · by_cases l : e.source = v <;> by_cases r : e.target = v <;>
        simp [cut,relabel,atSite,atOld,l,r,ih,shift]
    · have off : e.source ≠ v ∧ e.target ≠ v := by
        simp [keep] at cut
        grind
      simp [cut,ih,atSite,off]

/-- The complete expanded neighbour inventory of any original site outside
the two cut endpoints is transported by the hydrogen-index embedding. -/
theorem inventory_off_cut {m : RawMolecule} {a b v : Nat} (ad : m.Admissible)
    (edge : single a b ∈ m.bonds) (old : v < m.atomCount) (left : v ≠ a) (right : v ≠ b) :
    (inventory (RingOpeningDonor.cutAndCap m a b) v).Perm
      ((inventory m.withExplicitHydrogens v).map (shift m.atomCount)) := by
  let k := m.atomCount
  let f := k+2+(schedule m).sum
  have raw := (expanded_edit ad edge).filterMap (atSite v)
  have newH (p q : Nat) (hp : v < p) (hq : v < q) : (batch p q 3).filterMap (atSite v) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    simp [atSite,show p ≠ v by omega,show q+i ≠ v by omega]
  change List.Perm _ (((_ ++ [single a k,single b (k+1)] ++ batch k f 3 ++ batch (k+1) (f+3) 3)).filterMap _) at raw
  simp only [List.filterMap_append,records_at _ old left right,newH k f old (by dsimp [f,k]; omega),
    newH (k+1) (f+3) (by dsimp [k]; omega) (by dsimp [f,k]; omega),List.append_nil] at raw
  simpa [inventory,atSite,Ne.symm left,Ne.symm right,show k ≠ v by omega,show k+1 ≠ v by omega] using raw

private theorem old_Z {m : RawMolecule} {v} (old : v < m.atomCount) (a b) :
    (RingOpeningDonor.cutAndCap m a b).atomZAt v = m.withExplicitHydrogens.atomZAt v := by
  obtain ⟨x,hx⟩ := listGet?_exists_of_lt m.atoms v old
  have orig : m.atomAt? v = some x := hx
  have atCore : (core m a b).atomAt? v = some x := by
    simpa [core,atomAt?,listGet?_eq_getElem?,List.getElem?_append_left (show v < m.atoms.length from old)] using orig
  change (core m a b).withExplicitHydrogens.atomZAt v = _
  simp [atomZAt,(core m a b).withExplicitHydrogens_atomAt?_of_lt _ _ atCore,
    m.withExplicitHydrogens_atomAt?_of_lt _ _ orig]

private def fork (target : Bool) : Nat := if target then 0 else 3
private def row (n : Nat) (target : Bool) : List Entry :=
  if target then [(1,2),(start n false,1),(start n true,1)]
  else [(4,1),(PartnerTetherForks.beforeFork n,1),(PartnerTetherForks.side n,1)]

private theorem fork_inventory (n : Nat) (high right target : Bool) (j : Fin (n+3)) :
    (inventory (opened n high right j) (fork target)).Perm (row n target) := by
  let m := skeleton n true high
  have orig : (inventory m.withExplicitHydrogens (fork target)).Perm (row n target) := by
    cases target
    · exact PartnerTetherForks.fork_inventory_exact n true high false
    · exact root_inventory n true high
  have bound := (heavy_counts n true high).1
  have small : fork target < 5 := by cases target <;> decide
  have cut : 5 ≤ cutAtom n right j := by cases right <;> simp [cutAtom,start]; omega
  have tr := inventory_off_cut (old_admit n high) (cut_present n high right j)
    (v := fork target) (by omega) (by omega) (by omega)
  apply (tr.trans (orig.map _)).trans
  have unchanged : (row n target).map (shift m.atomCount) = row n target := by
    apply (List.map_congr_left (g := id) _).trans (List.map_id ..)
    rintro ⟨i,w⟩ he
    have low : i < m.atomCount := by
      change i < (skeleton n true high).atomCount
      rw [bound]
      cases target <;> simp [row,start,PartnerTetherForks.beforeFork,PartnerTetherForks.side] at he <;> omega
    simp [shift,embed,low]
  change ((row n target).map (shift m.atomCount)).Perm _
  rw [unchanged]

private theorem fork_ids {n high right target} {j : Fin (n+3)} {p : CanonicalBranchNode}
    (place : p.atom = fork target) (live : p.provenance = .realAtom) (deep : 2 < p.history.length)
    (parent : p.parent = if target then start n right else PartnerTetherForks.beforeFork n) :
    let m := opened n high right j
    ((m.canonicalChildren p).map CanonicalBranchNode.atom).Perm
      (if target then [1,1,start n (!right)] else [4,PartnerTetherForks.side n]) := by
  intro m
  have inv : (inventory m p.atom).Perm (row n target) := place ▸ fork_inventory ..
  have exactOrders : ∀ e ∈ row n target, m.canonicalBondOrder p e.1 = e.2 := by
    rintro ⟨a,k⟩ mem
    rw [deep_order _ _ _ deep]
    refine local_order _ _ _ _ ?_ (inv.mem_iff.mpr mem) ?_
    · rw [place]; cases target <;> simp [fork,row,start,PartnerTetherForks.beforeFork,PartnerTetherForks.side] at mem ⊢ <;> omega
    · intro w hw
      have other := inv.mem_iff.mp hw
      cases target <;> simp [row,start,PartnerTetherForks.beforeFork,PartnerTetherForks.side] at mem other <;> grind
  have h := children_from_inventory m p _ (by simp [CanonicalBranchNode.forcedLeaf,live]) inv
  rw [copies_agree _ _ _ exactOrders] at h
  have ids := h.map CanonicalBranchNode.atom
  cases target <;> cases right <;>
    simpa [row,weighted,List.range_succ,parent,start,PartnerTetherForks.beforeFork,PartnerTetherForks.side,
      List.erase_cons,child] using ids

private def approach (n : Nat) (right target : Bool) :=
  if target then (arm n right).reverse else CappedDonorPaths.tether n

private def firstRows (target : Bool) : RingRationalLigand.Table :=
  if target then [[([],6)],[([0],6),([1],6),([2],6)]] else [[([],6)],[([0],6),([1],6)]]

private theorem opened_carbon (n : Nat) (high right : Bool) (j : Fin (n+3)) (i : Nat)
    (small : i < alkeneArm n) : (opened n high right j).atomZAt i = 6 := by
  apply (old_Z (m := skeleton n true high) (v := i) _ _ _).trans (base_carbon ..)
  · rw [(heavy_counts ..).1]; dsimp [alkeneArm] at small; omega
  · exact small

private theorem read_rows {m : RawMolecule} {gen p t} (built : RingCoreCopies.occurrenceTree? m gen p = some t)
    (ids : List Nat) (perm : ((m.canonicalChildren p).map CanonicalBranchNode.atom).Perm ids) :
    nuclear m 1 (forwardTree t) = stack (m.atomZAt p.atom) (ids.map fun i => singleton (m.atomZAt i)) := by
  obtain ⟨q,cs⟩ := t
  have eq : q = p := tree_root built
  subst q
  have names := congrArg (List.map CanonicalBranchNode.atom) (all_sources built)
  simp only [children,List.map_map] at names
  have same := (names ▸ perm : (cs.toList.map (CanonicalBranchNode.atom ∘ source)).Perm ids)
  have key (u : CanonicalSourceTree) : nuclear m 0 (forwardTree u) = singleton (m.atomZAt (source u).atom) := by cases u; rfl
  simp only [forwardTree,nuclear,forward_children,List.map_map]
  apply stack_perm
  simpa only [List.map_map,Function.comp_def,key] using same.map (fun i => singleton (m.atomZAt i))

/-- At every allowed cut, the donor-rooted reader observes three outward
carbon entries at atom 0 and two at atom 3. Both tips are n+5 bonds away. -/
theorem donor_fork (n : Nat) (high right target : Bool) (j : Fin (n+3)) :
    let m := opened n high right j
    let xs := approach n right target ++ [fork target]
    ∃ t c, RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 2) = some t ∧
      RingTwoSidedDonors.follow? xs ⟨t,none⟩ = some c ∧ xs.length = n+5 ∧
      nuclear m 1 (forwardTree c.tree) = firstRows target := by
  intro m xs
  have reached : Reached m (approach n right target) (fork target) := by
    cases target
    · exact (three_rays n high right j).2.2.1
    · exact (three_rays n high right j).2.1
  obtain ⟨t,c,built,walk,atom,live,hist,sub⟩ := reached
  let p := source c.tree
  have len : (approach n right target).length = n+4 := by cases target <;> simp [approach,arm,CappedDonorPaths.tether]
  refine ⟨t,c,built,walk,by simp [xs,len],?_⟩
  have depth : 2 < p.history.length := by change 2 < (source c.tree).history.length; rw [hist]; simp [len]
  have pr : p.parent = if target then start n right else PartnerTetherForks.beforeFork n := by
    have atEnd := tree_root (followed xs _ _ _ _ built walk).2
    change (source c.tree).parent = _
    rw [atEnd]
    cases target
    · have last : CappedDonorPaths.tether n = List.range' (5+2*(n+4)) (n+3) ++ [PartnerTetherForks.beforeFork n] := by
        rw [CappedDonorPaths.tether,List.range'_concat]; simp [PartnerTetherForks.beforeFork]; omega
      simp [RingRawForkExchange.walk,xs,approach,last,List.foldl_append]
    · have last : (arm n right).reverse = (List.range' (start n right+1) (n+3)).reverse ++ [start n right] := by
        simp [arm,List.range'_succ (n := n+3)]
      simp [RingRawForkExchange.walk,xs,approach,last,List.foldl_append]
  rw [read_rows sub _ (fork_ids (high := high) (j := j) atom live depth pr),atom]
  have six (i) (hi : i < alkeneArm n) : m.atomZAt i = 6 := opened_carbon n high right j i hi
  have f : m.atomZAt (fork target) = 6 := six _ (by cases target <;> simp [fork,alkeneArm]; omega)
  have one := six 1 (by dsimp [alkeneArm]; omega)
  have four := six 4 (by dsimp [alkeneArm]; omega)
  have branch := six (start n (!right)) (by cases right <;> simp [start,alkeneArm] <;> omega)
  have side := six (PartnerTetherForks.side n) (by dsimp [PartnerTetherForks.side,alkeneArm]; omega)
  rw [f]
  cases target <;> simp only [Bool.false_eq_true,if_false,if_true,List.map_cons,List.map_nil,one,four,branch,side] <;> rfl

end CappedForkRows
assert_kernel_only CappedForkRows.inventory_off_cut
assert_kernel_only CappedForkRows.donor_fork
