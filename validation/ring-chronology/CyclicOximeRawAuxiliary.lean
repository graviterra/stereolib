import RingPendantInventory
import CyclicOximeCircuitReader

namespace CyclicOximeRawAuxiliary
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary RingCoreCopies
open RingReturnWalk RingReturnItinerary RingReturnJunction CyclicOximeCircuitBonds CyclicOximeFourSides
open CyclicOximeOccurrenceStem CyclicOximeTerminalInventory CyclicOximeSparseStem CyclicOximeAuxiliaryRanks
open private source children cut incidentAt? coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open private tree_root from TetraStereo.Engine.RingRawForkExchange
open private singles from PartnerDonorBranches
open private view extra from CyclicOximeImineProjection
open private child from TetraStereo.Engine.RingEndocyclicCoreCut

structure Route where
  imine : Nat
  nitrogen : Nat
  donor : Nat
  a : Nat
  as' : List Nat
  b : Nat
  bs : List Nat
  hydrogen : Nat
  stem : List Nat
  endCarbon : Nat
  tipChildren : List Nat
  tip : Tip

namespace Route
def path (s : Route) := (s.a :: s.as') ++ [s.donor]
def past (s : Route) := s.donor :: ((s.a :: s.as').reverse ++ [s.imine])
def back (s : Route) := previous s.a s.as'
def opposite (s : Route) := previous s.b s.bs
def pendant (s : Route) := s.stem.headD s.endCarbon
def beforeEnd (s : Route) := s.stem.foldl (fun _ a => a) s.donor
def order (s : Route) := ranked s.tip s.stem.length (s.as'.length+1) s.pendant s.back s.b s.hydrogen
end Route

/-- Raw graph hypotheses for one traversal, with the two ring arms written
in circuit order and the pendant written away from the tetrahedron. -/
structure Bonds (m : RawMolecule) (s : Route) : Prop where
  outward : Arm m s.imine (s.a::s.as') s.donor
  homeward : Arm m s.donor (s.b::s.bs) s.imine
  side : Arm m s.donor s.stem s.endCarbon
  simple : ((s.imine :: s.a :: s.as') ++ s.donor :: s.b :: s.bs).Nodup
  equal : s.as'.length = s.bs.length
  stemSimple : (s.endCarbon :: s.stem).Nodup
  free : (s.endCarbon :: s.stem).Disjoint s.past
  freeH : s.hydrogen ∉ s.past
  imineBonds : (PartnerDonorBranches.inventory m s.imine).Perm [(s.a,1),(s.opposite,1),(s.nitrogen,2)]
  imineIDs : [s.imine,s.a,s.opposite,s.nitrogen].Nodup
  imineZ : [s.imine,s.a,s.opposite,s.nitrogen].map m.atomZAt = [6,6,6,7]
  donorBonds : (PartnerDonorBranches.inventory m s.donor).Perm (singles [s.back,s.b,s.pendant,s.hydrogen])
  noSelf : s.donor ∉ [s.back,s.b,s.pendant,s.hydrogen]
  donorC : m.atomZAt s.donor = 6
  hydrogenZ : m.atomZAt s.hydrogen = 1
  hydrogenBond : PartnerDonorBranches.inventory m s.hydrogen = [(s.donor,1)]
  tipBonds : (PartnerDonorBranches.inventory m s.endCarbon).Perm (singles (s.beforeEnd :: s.tipChildren))
  tipNoSelf : s.endCarbon ∉ s.beforeEnd :: s.tipChildren
  tipZ : (s.tipChildren.map m.atomZAt).Perm s.tip.labels

theorem frontier {m s tree g} (v : Bonds m s) (iso : m.localizedMancudeEdges = [])
    (built : occurrenceTree? m g (canonicalCenterRoot s.imine) = some tree) (drop : Bool) :
    Nonempty (Frontier m s.imine s.path (view s.imine s.nitrogen drop tree) s.tip s.stem.length
      (s.as'.length+1) s.pendant s.back s.b s.hydrogen) := by
  let root := canonicalCenterRoot s.imine
  let p := finish root (s.a::s.as') s.donor
  obtain ⟨c,gc,only,cb,src,inv⟩ := CyclicOximeImineProjection.start v.imineBonds v.imineIDs v.imineZ iso built drop
  let back := cut (view s.imine s.nitrogen drop tree) c none
  change source back = root at src
  have z := v.imineZ
  simp only [List.map_cons,List.cons.injEq] at z
  have initial : Path m 0 back back := .stop (by simp [labeled,src,root,canonicalCenterRoot,canonicalRule1aLabelAuthoritative?,z.1])
  have nd := List.nodup_append'.mp v.simple
  have iFresh := List.nodup_cons.mp nd.1
  have dFresh := List.nodup_cons.mp nd.2.1
  have sep := List.disjoint_left.mp nd.2.2
  have outFree : ∀ a ∈ s.a::s.as', a ∉ root.history := by
    intro a ha eq
    exact iFresh.1 (List.mem_singleton.mp eq ▸ ha)
  have real : p.provenance = .realAtom := fresh ⟨fun hd => sep (List.mem_cons_of_mem _ hd) List.mem_cons_self,
    fun hd => sep List.mem_cons_self (List.mem_singleton.mp hd ▸ List.mem_cons_self)⟩
  have hist : p.history = s.past := by
    change s.donor :: (through root (s.a::s.as')).history = _
    rw [history]; rfl
  have homeFree : ∀ a ∈ s.b::s.bs, a ∉ p.history := by
    intro a ha hit
    rw [hist] at hit
    rcases List.mem_cons.mp hit with eq|rest
    · exact dFresh.1 (eq ▸ ha)
    · rcases List.mem_append.mp rest with left|right
      · exact sep (List.mem_cons_of_mem _ (List.mem_reverse.mp left)) (List.mem_cons_of_mem _ ha)
      · exact sep (List.mem_singleton.mp right ▸ List.mem_cons_self) (List.mem_cons_of_mem _ ha)
  have parent : p.parent = s.back := previous_eq (nextNode root s.a) s.as'
  have wi := walk (p := root) v.outward iFresh.2 outFree
  obtain ⟨dt,left,gt,bt,pr,live,inc,sp⟩ := joined wi real cb initial
    (congrArg CanonicalBranchNode.atom src) (congrArg CanonicalBranchNode.provenance src)
  have cutAt : incidentAt? s.path none (view s.imine s.nitrogen drop tree) = some (left :: children dt) := by
    dsimp only [selects] at only
    simpa only [Route.path,List.cons_append,incidentAt?,only] using inc
  obtain ⟨dead,pend,H,fb,fq,pe,db,pb,sh,leaf⟩ := RingPendantInventory.junction (p := p) bt real
    (parent ▸ v.noSelf) (parent ▸ v.donorBonds) v.hydrogenZ v.hydrogenBond
  have rev : p.history.reverse = s.imine :: s.path := by simp [hist,Route.past,Route.path]
  obtain ⟨de,dp,_,_,empty⟩ := closure (p := p) v.homeward dFresh.2 homeFree rev db
  have free := List.disjoint_left.mp v.free
  have stemFree : ∀ a ∈ s.stem, a ∉ p.history := fun a ha => hist ▸ free (List.mem_cons_of_mem _ ha)
  have endFree : s.endCarbon ∉ p.history := hist ▸ free List.mem_cons_self
  have tipParent : (through p s.stem).atom = s.beforeEnd := previous_eq p s.stem
  obtain ⟨pt,pp,pi⟩ := RingPendantInventory.pendant (p := p) v.side (List.nodup_cons.mp v.stemSimple).2
    stemFree ⟨(List.nodup_cons.mp v.stemSimple).1,endFree⟩ (tipParent ▸ v.tipNoSelf) (tipParent ▸ v.tipBonds) v.tipZ
    (by cases s.tip <;> decide) pb
  have sd := tree_root db
  have sq := tree_root pb
  have qFree : s.pendant ∉ p.history := by
    cases hs : s.stem with
    | nil => simpa [Route.pendant,hs] using endFree
    | cons x xs => simpa [Route.pendant,hs] using stemFree x (hs ▸ List.mem_cons_self)
  change (source left).atom = p.parent at pr
  have all : (left :: children dt).Perm [pend,left,dead,H] := (pe.cons left).trans (List.perm_middle (a := pend) (l₁ := [left,dead]) (l₂ := [H]))
  refine ⟨⟨_,pend,left,dead,H,pt,back,de,extra drop,cutAt,all,?_,pp,?_,?_,pi,inv,?_,leaf,?_⟩⟩
  · simp only [List.map_cons,List.map_nil,sd,sq,sh,pr,parent]; rfl
  · simpa using sp
  · simpa [v.equal] using dp
  · simp [Inventory,empty]
  · intro x hx
    have mem := all.mem_iff.mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e|e
    · simp [e,sq,nextNode,child,qFree]
    · exact e ▸ live
    · simp [e,sd,nextNode,child,homeFree _ List.mem_cons_self]
    · simp [e,sh,nextNode,child,hist,v.freeH]

/-- The public imine-rooted donor order follows from raw bond and atom
inventories. The branches, their compiled keys and the admissible core tree
are all constructed within the proof. -/
theorem raw_order {m s} (v : Bonds m s) (iso : m.localizedMancudeEdges = [])
    (admitted : m.StereochemicalAdmissible) (rootIn : s.imine < m.atomCount)
    (doubleBond : m.bondOrder s.imine s.nitrogen = 2) (length : s.path.length ≤ m.atomCount)
    (ns : (m.writtenNeighbors s.donor).Perm [s.pendant,s.back,s.b,s.hydrogen])
    (physical : RingSilentPair.Neighbors m s.donor (m.writtenNeighbors s.donor)) :
    invariantDonorOrder? m s.imine s.path [(s.imine,s.nitrogen)] = some s.order := by
  obtain ⟨tree,built⟩ := RingRawForkExchange.root_tree_total (m := m)
    (fun b mem => ⟨(admitted.1.1 b mem).1,(admitted.1.1 b mem).2.1⟩) rootIn
  have core : coreTree? m s.imine [(s.imine,s.nitrogen)] = some tree := by
    simpa [coreTree?,rootIn,admitted,doubleBond,Nat.iterate,mem_eraseDups_iff_mem_lawful] using built
  have site : s.path.getLast?.getD s.imine = s.donor := by simp only [Route.path,List.getLast?_append_cons,List.getLast?_singleton,Option.getD_some]
  apply consensus iso length core (site ▸ v.donorC) (site ▸ ns) (site ▸ physical)
  intro chosen sub
  cases sub with
  | cons _ tail => cases tail; exact frontier v iso built false
  | cons₂ _ tail => cases tail; exact frontier v iso built true

end CyclicOximeRawAuxiliary
assert_kernel_only CyclicOximeRawAuxiliary.raw_order
