import RingReturnJunction

namespace CyclicOximeBondReturn
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCoreCopies RingReturnWalk
open RingReturnItinerary RingReturnJunction CyclicOximeOccurrenceStem CyclicOximeTerminalInventory
open CyclicOximeReturnTotal
open private source children incidentAt? coreTree? cut from TetraStereo.Engine.RingAlkeneAuxiliary
open private tree_root from TetraStereo.Engine.RingRawForkExchange
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private side? from CyclicOximeReturnOrientation

/-- Local bond tests at the root and imine, and a pair of physical
methylene arms. All fields are inspectable before constructing a tree. -/
structure Circuit (m : RawMolecule) (d i u : Nat) (us : List Nat) (v : Nat) (vs : List Nat) : Prop where
  inRange : d < m.atomCount
  admitted : m.StereochemicalAdmissible
  rootZ : m.atomZAt d = 6
  outward : Arm m d (u::us) i
  homeward : Arm m i (v::vs) d
  simple : ((d :: u :: us) ++ i :: v :: vs).Nodup
  equal : us.length = vs.length
  rootRay : ((m.canonicalChildren (canonicalCenterRoot d)).filter (selects u)) = [nextNode (canonicalCenterRoot d) u]
  rootLabels : ∀ n ∈ m.canonicalChildren (canonicalCenterRoot d),
    m.canonicalRule1aLabelAuthoritative? n = some ⟨m.atomZAt n.atom,1⟩
  rootInventory : ((m.canonicalChildren (canonicalCenterRoot d)).map (fun n => m.atomZAt n.atom)).Perm [6,6,6,1]
  backEmpty : let p := finish (canonicalCenterRoot d) (u::us) i
              ((m.canonicalChildren p).filter (selects p.parent)) = []
  forwardRay : let p := finish (canonicalCenterRoot d) (u::us) i
               ((m.canonicalChildren p).filter (selects v)) = [nextNode p v]

private theorem root_cut {m : RawMolecule} {t c d u g} (built : occurrenceTree? m g (canonicalCenterRoot d) = some t)
    (mem : c ∈ children t) (sc : source c = nextNode (canonicalCenterRoot d) u)
    (z : m.atomZAt u = 6) (labels : ∀ n ∈ m.canonicalChildren (canonicalCenterRoot d),
      m.canonicalRule1aLabelAuthoritative? n = some ⟨m.atomZAt n.atom,1⟩)
    (inventory : ((m.canonicalChildren (canonicalCenterRoot d)).map (fun n => m.atomZAt n.atom)).Perm [6,6,6,1]) :
    Inventory m (cut t c none) [6,6,1] := by
  have sources := all_sources built
  have orig : ((children t).map (charge m)).Perm [6,6,6,1] := by
    simpa [← sources,List.map_map,charge,Function.comp_def] using inventory
  have take := (List.perm_cons_erase mem).map (charge m)
  have head : charge m c = 6 := by simpa [charge,sc] using z
  simp only [List.map_cons,head] at take
  have rem := (take.symm.trans orig).cons_inv
  have kids : children (cut t c none) = (children t).erase c := by simp [cut,children]
  refine ⟨?_,by simpa [kids] using rem,by decide⟩
  intro x hx
  rw [kids] at hx
  apply labels _ (sources ▸ List.mem_map_of_mem (List.mem_of_mem_erase hx))

private theorem side_read {ls : List Tree} {a : Nat} {t : Tree}
    (h : ls.filter (fun u => selects a (source u)) = [t]) : side? ls a = some t := by
  simp only [selects,Bool.and_comm] at h
  unfold side?
  rw [h]

/-- From the listed physical bonds and the two junction expansions, build
the actual incidence, both arms, and the two terminal inventories. -/
theorem reconstruct {m d i u us v vs} (s : Circuit m d i u us v vs) :
    Nonempty (ReturnPaths m d ((u::us) ++ [i]) (finish (canonicalCenterRoot d) (u::us) i).parent v
      (us.length+1)) := by
  let root := canonicalCenterRoot d
  let p := finish root (u::us) i
  obtain ⟨t,built⟩ := RingRawForkExchange.root_tree_total (m := m)
    (fun b mem => ⟨(s.admitted.1.1 b mem).1,(s.admitted.1.1 b mem).2.1⟩) s.inRange
  have core : coreTree? m d [] = some t := by simp [coreTree?,s.inRange,s.admitted,built]
  obtain ⟨c,gc,only,sc,cb⟩ := unique_child built s.rootRay
  have cIn : c ∈ children t := (List.mem_filter.mp (only ▸ List.mem_cons_self)).1
  have z : m.atomZAt u = 6 := by cases s.outward; assumption
  let back := cut t c none
  have backSource : source back = root := by
    change source t = root
    exact tree_root built
  have initial : Path m 0 back back := .stop (by simp [labeled,backSource,root,canonicalCenterRoot,
    canonicalRule1aLabelAuthoritative?,s.rootZ])
  have liveInv := root_cut built cIn sc z s.rootLabels s.rootInventory
  have nd := List.nodup_append'.mp s.simple
  have dFresh := List.nodup_cons.mp nd.1
  have iFresh := List.nodup_cons.mp nd.2.1
  have sep := List.disjoint_left.mp nd.2.2
  have outFree : ∀ a ∈ u :: us, a ∉ root.history := by
    intro a ha
    simp only [root,canonicalCenterRoot,List.mem_singleton]
    exact fun e => dFresh.1 (e ▸ ha)
  have iAway : i ∉ (u::us) ∧ i ∉ root.history := by
    constructor
    · exact fun hi => sep (List.mem_cons_of_mem d hi) List.mem_cons_self
    · intro hi
      have : i = d := List.mem_singleton.mp hi
      exact sep List.mem_cons_self (this ▸ List.mem_cons_self)
  have wi := walk (p := root) s.outward dFresh.2 outFree
  have real : p.provenance = .realAtom := fresh iAway
  have inHist : p.history = i :: ((u :: us).reverse ++ [d]) := by
    change i :: (through root (u::us)).history = _
    rw [history]; rfl
  have homeFree : ∀ a ∈ v :: vs, a ∉ p.history := by
    intro a ha
    rw [inHist]
    intro hit
    rcases List.mem_cons.mp hit with eq | inPath
    · exact iFresh.1 (eq ▸ ha)
    · rcases List.mem_append.mp inPath with inside | atRoot
      · exact sep (List.mem_cons_of_mem _ (List.mem_reverse.mp inside)) (List.mem_cons_of_mem _ ha)
      · exact sep (List.mem_singleton.mp atRoot ▸ List.mem_cons_self) (List.mem_cons_of_mem i ha)
  obtain ⟨tip,left,gt,b,pr,live,inc,sp⟩ := joined wi real cb initial
    (congrArg CanonicalBranchNode.atom backSource) (congrArg CanonicalBranchNode.provenance backSource)
  change (source left).atom = p.parent at pr
  obtain ⟨right,gr,rOnly,_,rb⟩ := unique_child b s.forwardRay
  have rooted : p.history.reverse = d :: ((u::us) ++ [i]) := by simp [inHist]
  obtain ⟨endTip,endSp,endId,dup,empty⟩ := closure (p := p) s.homeward iFresh.2 homeFree rooted rb
  have noBack : (children tip).filter (fun x => selects p.parent (source x)) = [] := by
    exact List.map_eq_nil_iff.mp ((filter_sources b _).trans s.backEmpty)
  have distinct : p.parent ≠ v := by
    intro e
    have clash := s.forwardRay
    change (m.canonicalChildren p).filter (selects v) = [_] at clash
    rw [← e,s.backEmpty] at clash
    contradiction
  have atI : incidentAt? ((u::us) ++ [i]) none t = some (left :: children tip) := by
    dsimp only [selects] at only
    simpa only [List.cons_append,incidentAt?,only] using inc
  have leftIn : selects p.parent (source left) = true := by simp [selects,CanonicalBranchNode.forcedLeaf,live,pr]
  have leftOut : selects v (source left) = false := by simp [selects,pr,distinct]
  have emptyInv : Inventory m endTip [] := by simp [Inventory,empty]
  refine ⟨⟨t,_,left,right,back,endTip,core,atI,side_read ?_,side_read ?_,distinct,?_,?_,
    congrArg CanonicalBranchNode.atom backSource,congrArg CanonicalBranchNode.provenance backSource,
    endId,dup,liveInv,emptyInv⟩⟩
  · change (left :: children tip).filter (fun x => selects p.parent (source x)) = [left]
    simp [leftIn,noBack]
  · change (left :: children tip).filter (fun x => selects v (source x)) = [right]
    simp [leftOut,rOnly]
  · simpa using sp
  · simpa [s.equal] using endSp

end CyclicOximeBondReturn
assert_kernel_only CyclicOximeBondReturn.reconstruct
