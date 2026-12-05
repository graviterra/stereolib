import RingProjectedComponentTotal

namespace CyclicOximeImineProjection
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCoreCopies RingReturnWalk
open RingReturnJunction CyclicOximeOccurrenceStem CyclicOximeTerminalInventory
open private source children cut from TetraStereo.Engine.RingAlkeneAuxiliary
open private child from TetraStereo.Engine.RingEndocyclicCoreCut
open private copies from PartnerDonorBranches
open private reorder from RingReturnWalk
open private tree_root from TetraStereo.Engine.RingRawForkExchange
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private child_tree from TetraStereo.Engine.RingInteriorCarbonRanks

private theorem expand {m : RawMolecule} {i a b n}
    (bonds : (PartnerDonorBranches.inventory m i).Perm [(a,1),(b,1),(n,2)]) (ids : [i,a,b,n].Nodup) :
    let r := canonicalCenterRoot i
    (m.canonicalChildren r).Perm [nextNode r a,nextNode r b,nextNode r n,child r (n,1)] := by
  let r := canonicalCenterRoot i
  simp only [List.nodup_cons,List.mem_cons,not_or] at ids
  have order (u w : Nat) (mem : (u,w) ∈ [(a,1),(b,1),(n,2)]) : m.canonicalBondOrder r u = w := by
    change m.bondOrder i u = w
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    apply PartnerDonorBranches.local_order m i u w (by rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto)
    · apply bonds.mem_iff.mpr
      rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    · intro j hj
      have e := bonds.mem_iff.mp hj
      simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at e
      rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  have all := PartnerDonorBranches.children_from_inventory m r _ rfl bonds
  have one := order a 1 (by simp)
  have other := order b 1 (by simp)
  have two := order n 2 (by simp)
  simp only [List.flatMap_cons,List.flatMap_nil,copies,one,other,two,
    show List.range 1 = [0] by rfl,show List.range 2 = [0,1] by rfl,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append] at all
  have absent : (r.parent,0) ∉ [(a,0),(b,0),(n,0),(n,1)] := by
    change (i,0) ∉ _
    simp_all
  simpa only [List.erase_of_not_mem absent,List.map_cons,List.map_nil] using all

private def view (i n : Nat) (drop : Bool) (t : Tree) :=
  project (joins [(i,n)]) (joins (if drop then [(i,n)] else [])) t

private def extra (drop : Bool) := if drop then [6] else [7,6]

/-- At the raw imine carbon, both ring branches leave the core and keep
their complete original trees. Cutting away one branch leaves the other
carbon and one or two nitrogen labels, depending on the pi-copy choice. -/
theorem start {m : RawMolecule} {i a b n t g}
    (bonds : (PartnerDonorBranches.inventory m i).Perm [(a,1),(b,1),(n,2)]) (ids : [i,a,b,n].Nodup)
    (zs : [i,a,b,n].map m.atomZAt = [6,6,6,7]) (iso : m.localizedMancudeEdges = [])
    (built : occurrenceTree? m g (canonicalCenterRoot i) = some t) (drop : Bool) :
    ∃ c f, (children (view i n drop t)).filter (fun x => selects a (source x)) = [c] ∧
      occurrenceTree? m f (nextNode (canonicalCenterRoot i) a) = some c ∧
      source (cut (view i n drop t) c none) = canonicalCenterRoot i ∧
      Inventory m (cut (view i n drop t) c none) (7 :: extra drop) := by
  let r := canonicalCenterRoot i
  obtain ⟨xs,perm,labels⟩ := reorder source (xs := children t) (ys := [nextNode r a,nextNode r b,nextNode r n,child r (n,1)]) (by rw [all_sources built]; exact expand bonds ids)
  simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at labels
  obtain ⟨A,_,rfl,sA,B,_,rfl,sB,N,_,rfl,sN,D,_,rfl,sD,rfl⟩ := labels
  obtain ⟨fuel,_,builtA⟩ := child_tree built (perm.mem_iff.mpr (by simp : A ∈ [A,B,N,D]))
  let core := joins [(i,n)]
  let once := joins (if drop then [(i,n)] else [])
  let NP := project core once N
  let target := if drop then [A,B,NP] else [A,B,NP,D]
  have root := tree_root built
  have ne := ids
  simp only [List.nodup_cons,List.mem_cons,not_or] at ne
  have pc (u : Tree) (atom : Nat) (s : source u = nextNode r atom) (away : atom ≠ n) :
      RingProjectedComponentTotal.projectChild core once r u = some u := by
    cases u with
    | node p cs =>
      change p = nextNode r atom at s
      subst p
      simp [RingProjectedComponentTotal.projectChild,core,joins,r,canonicalCenterRoot,nextNode,child,Ne.symm away,show n ≠ i by tauto]
  have pn : RingProjectedComponentTotal.projectChild core once r N = some NP := by
    cases N with
    | node p cs =>
      change p = nextNode r n at sN
      subst p
      simp [RingProjectedComponentTotal.projectChild,core,joins,r,canonicalCenterRoot,nextNode,child,show n ≠ i by tauto,NP]
  have pd : RingProjectedComponentTotal.projectChild core once r D = if drop then none else some D := by
    cases D with
    | node p cs =>
      change p = child r (n,1) at sD
      subst p
      cases drop <;> simp [RingProjectedComponentTotal.projectChild,core,once,joins,r,canonicalCenterRoot,child,show n ≠ i by tauto]
  have projected : (children (view i n drop t)).Perm target := by
    have eqn : children (view i n drop t) = (children t).filterMap (RingProjectedComponentTotal.projectChild core once r) := by
      cases t with
      | node p cs =>
        change p = r at root
        subst p
        exact RingProjectedComponentTotal.childList ..
    rw [eqn]
    have q := perm.filterMap (RingProjectedComponentTotal.projectChild core once r)
    rw [show [A,B,N,D].filterMap (RingProjectedComponentTotal.projectChild core once r) = target by
      cases drop <;> simp [target,pc A a sA (by tauto),pc B b sB (by tauto),pn,pd]] at q
    exact q
  have np : source NP = nextNode r n := by cases N; exact sN
  have tags (x) (hx : x ∈ target) : labeled m x (charge m x) := by
    have mem : x = A ∨ x = B ∨ x = NP ∨ x = D := by
      cases drop <;> simp [target] at hx <;> tauto
    rcases mem with e|e|e|e <;> rw [e] <;>
      simp [labeled,charge,sA,sB,np,sD,canonicalRule1aLabelAuthoritative?,mancudeRule1aLabelAuthoritative?,
        iso,containsUndirectedEdge,nextNode,child,r,canonicalCenterRoot,show a ≠ i by tauto,
        show b ≠ i by tauto,show n ≠ i by tauto]
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at zs
  have only := projected.filter (fun x => selects a (source x))
  have sa (x : Tree) (z : Nat) (e : source x = nextNode r z) (off : z ≠ i) :
      selects a (source x) = (z == a) := by
    simp [selects,e,CanonicalBranchNode.forcedLeaf,nextNode,child,r,canonicalCenterRoot,off]
  have pick : target.filter (fun x => selects a (source x)) = [A] := by
    have aa := sa A a sA (by tauto)
    have bb := sa B b sB (by tauto)
    have nn := sa NP n np (by tauto)
    have dd : selects a (source D) = false := by simp [selects,sD,CanonicalBranchNode.forcedLeaf,child]
    cases drop <;> simp [target,aa,bb,nn,dd,show b ≠ a by tauto,show n ≠ a by tauto]
  rw [pick] at only
  have kids : children (cut (view i n drop t) A none) = (children (view i n drop t)).erase A := by simp [cut,children]
  have rem : ((children (view i n drop t)).erase A).Perm (if drop then [B,NP] else [B,NP,D]) := by
    have pe := projected.erase A
    cases drop <;> simpa [target] using pe
  refine ⟨A,fuel,List.perm_singleton.mp only,sA ▸ builtA,?_,?_,?_,?_⟩
  · cases t; exact root
  · intro x hx
    rw [kids] at hx
    exact tags _ (projected.mem_iff.mp (List.mem_of_mem_erase hx))
  · rw [kids]
    have unmoved := rem.map (charge m)
    have czB : charge m B = 6 := by simpa [charge,sB] using zs.2.2.1
    have czN : charge m NP = 7 := by simpa [charge,np] using zs.2.2.2.1
    have czD : charge m D = 7 := by simpa [charge,sD,child] using zs.2.2.2.1
    cases drop <;> simp [czB,czN,czD,extra] at unmoved ⊢ <;>
      exact unmoved.trans (by decide)
  · cases drop <;> decide

end CyclicOximeImineProjection
assert_kernel_only CyclicOximeImineProjection.start
