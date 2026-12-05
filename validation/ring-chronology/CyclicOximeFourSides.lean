import RingProjectedComponentTotal
import CyclicOximeAuxiliaryRanks
import PartnerFourRayOrder

namespace CyclicOximeFourSides
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary RingCoreCopies
open CyclicOximeOccurrenceStem CyclicOximeTerminalInventory CyclicOximeAuxiliaryRanks CyclicOximeSparseStem
open private source children incidentAt? strictDonorOrder? from TetraStereo.Engine.RingAlkeneAuxiliary
open private leaf_layer from CyclicOximeOccurrenceStem
open private select_order from PartnerFourRayOrder

/-- The four physical branches at one cut in a projected imine-rooted
tree. All evidence is local topology; no key reads or ranks are fields. -/
structure Frontier (m : RawMolecule) (root : Nat) (path : List Nat) (view : Tree)
    (tip : Tip) (t k p a b h : Nat) where
  sides : List Tree
  pend : Tree
  realArm : Tree
  closure : Tree
  hydrogen : Tree
  pendEnd : Tree
  realEnd : Tree
  deadEnd : Tree
  extra : List Nat
  found : incidentAt? path none view = some sides
  partition : sides.Perm [pend,realArm,closure,hydrogen]
  ids : [pend,realArm,closure,hydrogen].map (fun u => (source u).atom) = [p,a,b,h]
  pendPath : Path m t pend pendEnd
  realPath : Path m k realArm realEnd
  deadPath : Path m k closure deadEnd
  pendInv : Inventory m pendEnd tip.labels
  realInv : Inventory m realEnd (7::extra)
  deadInv : Inventory m deadEnd []
  leafH : HLeaf m hydrogen
  heads : ∀ u ∈ sides, (source u).provenance = .realAtom

/-- All four orders are derived through the same production permutation
search for any projected graph with the displayed physical incidences. -/
theorem ranked_at {m root path isoTree tip t k p a b h} (w : Frontier m root path isoTree tip t k p a b h)
    (siteC : m.atomZAt (path.getLast?.getD root) = 6)
    (ns : (m.writtenNeighbors (path.getLast?.getD root)).Perm [p,a,b,h])
    (physicalNs : RingSilentPair.Neighbors m (path.getLast?.getD root) (m.writtenNeighbors (path.getLast?.getD root)))
    (keys : ∀ u ∈ w.sides, ∃ z, CyclicOximeOccurrenceStem.key? m (2*m.atomCount+3) 1 isoTree u = some z) :
    projectedDonorOrder? m root path isoTree = some (ranked tip t k p a b h) := by
  let read := CyclicOximeOccurrenceStem.key? m (2*m.atomCount+3) 1 isoTree
  obtain ⟨pk,hp⟩ := keys w.pend (w.partition.mem_iff.mpr (by simp))
  obtain ⟨rk,hr⟩ := keys w.realArm (w.partition.mem_iff.mpr (by simp))
  obtain ⟨ck,hc⟩ := keys w.closure (w.partition.mem_iff.mpr (by simp))
  obtain ⟨hk,hh⟩ := keys w.hydrogen (w.partition.mem_iff.mpr (by simp))
  have id := w.ids
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at id
  let ray := fun u => do
    let v ← read u
    return (⟨(source u).atom,v.constitutional⟩ : DonorRay)
  let src := [physical p pk,physical a rk,physical b ck,physical h hk]
  have input : [w.pend,w.realArm,w.closure,w.hydrogen].mapM ray = some src := by
    simp [src,ray,read,hp,hr,hc,hh,physical,id]
  obtain ⟨rays,got,pe⟩ := RawLocalizedActualConstructedKeyTransport.mapM_perm_of_perm ray w.partition.symm input
  have before := ranked_strict tip w.extra
    (⟨w.pend,w.pendEnd,w.pendPath,w.pendInv,_,_,_,hp⟩ : Ray m t tip.labels pk)
    (⟨w.closure,w.deadEnd,w.deadPath,w.deadInv,_,_,_,hc⟩ : Ray m k [] ck)
    (⟨w.realArm,w.realEnd,w.realPath,w.realInv,_,_,_,hr⟩ : Ray m k (7::w.extra) rk)
    p a b (physical h hk) (leaf_layer w.leafH.1 w.leafH.2 hh)
  let target := ranked tip t k (physical p pk) (physical a rk) (physical b ck) (physical h hk)
  have perm : target.Perm src := by
    unfold target ranked src
    split <;> (try split) <;> first | exact List.Perm.refl _ | solve_by_elim (maxDepth := 8) [List.Perm.swap,List.Perm.cons,List.Perm.trans,List.Perm.refl]
  have full := perm.trans pe
  have sorted := select_order (m := m) full.subset full.length_eq.symm
    (before.imp (fun ord => (donorRayBefore_iff ..).mpr (Or.inl ord)))
  have ids : (w.sides.map (fun u => (source u).atom)).Perm (m.writtenNeighbors (path.getLast?.getD root)) := by
    exact (w.partition.map _).trans (w.ids ▸ ns.symm)
  have heads : w.sides.all (donorHead m root path) = true :=
    List.all_eq_true.mpr (fun u hu => by simp [donorHead,w.heads u hu])
  have raysRead : donorRays? m root path isoTree = some rays := by
    unfold donorRays?
    simp [w.found,guard,siteC,ns.length_eq,physicalNs,ids]
    rw [if_pos (List.all_eq_true.mp heads)]
    exact got
  have rep : target.map DonorRay.atom = ranked tip t k p a b h := by
    unfold target ranked
    split <;> (try split) <;> rfl
  exact Option.bind_eq_some_iff.mpr ⟨_,raysRead,rep ▸ sorted⟩

open private coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- A topology witness for each permitted choice forces the public consensus
to succeed. No comparator or production order is a premise. -/
theorem consensus {m root path tree core tip t k p a b h}
    (iso : m.localizedMancudeEdges = []) (length : path.length ≤ m.atomCount)
    (admitted : coreTree? m root core = some tree)
    (siteC : m.atomZAt (path.getLast?.getD root) = 6)
    (ns : (m.writtenNeighbors (path.getLast?.getD root)).Perm [p,a,b,h])
    (physicalNs : RingSilentPair.Neighbors m (path.getLast?.getD root) (m.writtenNeighbors (path.getLast?.getD root)))
    (frontiers : ∀ chosen, chosen.Sublist core →
      Nonempty (Frontier m root path (project (joins core) (joins chosen) tree) tip t k p a b h)) :
    invariantDonorOrder? m root path core = some (ranked tip t k p a b h) := by
  have built : occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot root) = some tree := by
    unfold coreTree? at admitted
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp admitted
    exact (Option.bind_eq_some_iff.mp rest).choose_spec.2
  apply (invariantDonorOrder_iff ..).mpr
  refine ⟨tree,admitted,?_⟩
  intro chosen valid
  obtain ⟨w⟩ := frontiers chosen valid
  exact ranked_at w siteC ns physicalNs (RingProjectedComponentTotal.projected_keys iso built _ _ length w.found)

end CyclicOximeFourSides
assert_kernel_only CyclicOximeFourSides.consensus
