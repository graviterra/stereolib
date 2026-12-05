import ExpandedMethylene
import DicationOpeningAnchor

/-! All three real donor paths, their actual spacer frames and the strict
four-ray order on the opened controls, for every internal cut. -/
namespace CappedDicationOrder
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open PartnerRingTopology PartnerDepth.Molecules PartnerDonorBranches PartnerHydrogenInventory
open CappedBondInventory CappedDicationGraph CappedDonorPaths CappedForkRows PartnerHalogenSpheres
open OpeningPriorityCertificate MethyleneOpening
open private fork approach firstRows opened_carbon from CappedForkRows
open private old_admit from CappedDicationGraph
open private size_core used_old from CappedBondInventory
open private used_formula from PartnerHydrogenInventory
open private two from PartnerMethyleneWalk
open private leaf from ExpandedMethylene
open private source children forwardTree tetraOrderIn? from TetraStereo.Engine.RingAlkeneAuxiliary
open private tree_root from TetraStereo.Engine.RingRawForkExchange
open private donor_counts total_after_expansion from PartnerDonorBranches
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private isH fork3 fork2 methyl from MethyleneOpening

private abbrev raw (n : Nat) (high right : Bool) (j : Fin (n+3)) :=
  core (skeleton n true high) (cutAtom n right j) (cutAtom n right j+1)

private theorem good {n high right} {j : Fin (n+3)} {i : Nat} (sp : PartnerMethyleneWalk.Spacer n i) :
    ExpandedMethylene.Spacer (raw n high right j) i := by
  have ⟨lo,hi⟩ := sp
  let m := skeleton n true high
  have old : i < m.atomCount := by change i < (skeleton n true high).atomCount; rw [(heavy_counts ..).1]; omega
  have h := two n true high i sp
  change ((blocks n true high).flatMap _).getD i 0 = 2 at h
  rw [← all_counts] at h
  have booked : m.hydrogenCountAt i = 2 := by
    simpa [m,List.getD_eq_getElem?_getD,show i < (skeleton n true high).atomCount from old] using h
  have ed := cut_present n high right j
  have ad := old_admit n high
  refine ⟨?_,(hydrogen_old ad ed old).trans booked,(used_old ad ed old).trans ?_,opened_carbon _ _ _ _ _ ?_⟩
  · rw [size_core,(heavy_counts ..).1]; omega
  · rw [used_formula]; dsimp [writtenValence]; split_ifs <;> omega
  · dsimp [alkeneArm]; omega

private def Ray (m : RawMolecule) (t : CanonicalSourceTree) (id k : Nat) (row : RingRationalLigand.Table) :=
  ∃ u ∈ children t, (source u).atom = id ∧ ∃ tip,
    peel? m k (forwardTree u) = some tip ∧ nuclear m 1 tip = row

private theorem recover {n high right} {j : Fin (n+3)} {sp : List Nat} {first tip len}
    {table : RingRationalLigand.Table} {t c}
    (built : RingCoreCopies.occurrenceTree? (opened n high right j) ((opened n high right j).atomCount+2)
      (canonicalCenterRoot 2) = some t)
    (walk : RingTwoSidedDonors.follow? (sp++[tip]) ⟨t,none⟩ = some c)
    (atTip : nuclear (opened n high right j) 1 (forwardTree c.tree) = table)
    (head : ∃ tail, sp = first::tail) (length : sp.length = len)
    (inside : ∀ i ∈ sp, PartnerMethyleneWalk.Spacer n i)
    (endIn : tip < (raw n high right j).atomCount) (endZ : (opened n high right j).atomZAt tip = 6) :
    Ray (opened n high right j) t first len table := by
  obtain ⟨tail,rfl⟩ := head
  have ad := CappedDicationTree.core_admitted (old_admit n high) (cut_present n high right j)
  obtain ⟨u,mem,id,peeled⟩ := ExpandedMethylene.path ad built
    (by rw [size_core,(heavy_counts ..).1]; omega) (fun i hi => good (inside i hi)) endIn endZ walk
  exact ⟨u,mem,id,_,length ▸ peeled,atTip⟩

private theorem fork_ray (n : Nat) (high right target : Bool) (j : Fin (n+3)) :
    let m := opened n high right j
    ∃ t, RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 2) = some t ∧
      Ray m t (if target then incoming n right else PartnerDonorBranches.tether n) (n+4) (firstRows target) := by
  intro m
  obtain ⟨t,c,built,walk,_,observed⟩ := donor_fork n high right target j
  refine ⟨t,built,recover built walk observed ?_ ?_ ?_ ?_ ?_⟩
  · cases target
    · exact ⟨_,rfl⟩
    · refine ⟨(List.range' (start n right) (n+3)).reverse,?_⟩
      simp [approach,arm,List.range'_concat (n := n+3),incoming]
  · cases target <;> simp [approach,CappedDonorPaths.tether,arm]
  · intro i hi
    cases target <;> cases right <;> simp [approach,CappedDonorPaths.tether,arm,start,List.mem_range'_1] at hi <;>
      unfold PartnerMethyleneWalk.Spacer <;> omega
  · rw [size_core,(heavy_counts ..).1]; cases target <;> dsimp [fork] <;> omega
  · apply opened_carbon
    cases target <;> dsimp [fork,alkeneArm] <;> omega

private theorem capped_ray (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    let m := opened n high right j
    ∃ t, RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 2) = some t ∧
      Ray m t (incoming n (!right)) (n+3-j.val) methyl := by
  intro m
  obtain ⟨t,c,built,walk,_,observed⟩ := CappedMethylObservation.donor_cap n high right j
  refine ⟨t,built,recover built walk observed ?_ (by simp [capRun]) ?_ ?_ ?_⟩
  · let k := n+2-j.val
    refine ⟨(List.range' (cutAtom n right j+1) k).reverse,?_⟩
    simp [capRun,show n+3-j.val = k+1 by dsimp [k]; omega,List.range'_concat (n := k),incoming,cutAtom]
    dsimp [k]; omega
  · intro i hi
    cases right <;> simp [capRun,cutAtom,start,List.mem_range'_1] at hi <;> unfold PartnerMethyleneWalk.Spacer <;> omega
  · rw [size_core,(heavy_counts ..).1]; dsimp [cap]; omega
  · let old := skeleton n true high
    let g := raw n high right j
    have id : cap n = old.atomCount+1 := by rw [show old.atomCount = _ from (heavy_counts n true high).1]; rfl
    have look : g.atomAt? (old.atomCount+1) = some (.aliphatic .C) := by
      simp [g,old,core,atomAt?,listGet?_eq_getElem?,atomCount]
    change g.withExplicitHydrogens.atomZAt (cap n) = 6
    simp [id,atomZAt,g.withExplicitHydrogens_atomAt?_of_lt _ _ look,materializedAtomSpec,AtomSpec.aliphatic,Element.atomicNumber]

def openOrder (n : Nat) (right : Bool) := [incoming n right,PartnerDonorBranches.tether n,incoming n (!right),8*n+37]

/-- The compiler assigns the three carbon branches and donor hydrogen
in this strict physical order, independently of where the opposite arm is cut. -/
theorem donor_order (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    let m := opened n high right j
    ∃ t, RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot 2) = some t ∧
      tetraOrderIn? m t (canonicalCenterRoot 2) = some (openOrder n right) := by
  intro m
  obtain ⟨t,built,a,am,aid,x,pa,ax⟩ := fork_ray n high right true j
  obtain ⟨s,bs,b,bm,bid,y,pb,by'⟩ := fork_ray n high right false j
  obtain ⟨v,bv,c,cm,cid,z,pc,cz⟩ := capped_ray n high right j
  obtain rfl := Option.some.inj (built.symm.trans bs)
  obtain rfl := Option.some.inj (built.symm.trans bv)
  let g := raw n high right j
  let p := canonicalCenterRoot 2
  have k := (heavy_counts n true high).1
  have sz : g.atomCount = 8*n+37 := by rw [show g.atomCount = _ from size_core ..,k]
  have ad := old_admit n high
  have cut := cut_present n high right j
  have base : 2 < (skeleton n true high).atomCount := by omega
  have oldH := donor_counts n true high
  have booked : g.hydrogenCountAt 2 = 1 := (hydrogen_old ad cut base).trans oldH.1
  have ex := CappedDicationTree.core_admitted ad cut
  have inside : 2 < g.atomCount := by omega
  obtain ⟨h,hm,hid,hh⟩ := leaf ex built (by rfl) inside inside
    (by simpa [canonicalCenterRoot] using inside) 0 (by change 0 < g.hydrogenCountAt 2; omega)
  have hnum : ExpandedMethylene.hydrogen g 2 0 = 8*n+37 := by
    have zero := oldH.2.2
    rw [counts,← all_counts] at zero
    have sched := schedule_core ad cut
    change schedule g = _ at sched
    have enough : 2 ≤ (schedule (skeleton n true high)).length := by simp [schedule]; omega
    change ((schedule (skeleton n true high)).take 2).sum = 0 at zero
    unfold ExpandedMethylene.hydrogen
    rw [sched,List.take_append_of_le_length enough,zero,sz]
  change (source h).atom = ExpandedMethylene.hydrogen g 2 0 at hid
  rw [hnum] at hid
  change (source a).atom = incoming n right at aid
  change (source b).atom = PartnerDonorBranches.tether n at bid
  have val : m.incidentBondOrderSum 2 = 4 := by
    change g.withExplicitHydrogens.incidentBondOrderSum 2 = _
    rw [total_after_expansion g _ inside,booked,used_old ad cut base,used_formula]
    rfl
  have bound := AuthoritativeCIPValenceBondingNumber.canonicalChildCopies_length_le_incidentBondOrderSum
    m p rfl (CappedDicationTree.opened_admitted n high right j).1 (CappedDicationTree.opened_admitted n high right j).2
  have width := congrArg List.length (all_sources built)
  have max : (children t).length ≤ 4 := by
    simp only [List.length_map] at width
    change (children t).length = (m.canonicalChildren p).length at width
    change (m.canonicalChildCopies p).length ≤ m.incidentBondOrderSum 2 at bound
    have w : (m.canonicalChildren p).length = (m.canonicalChildCopies p).length := by simp [p,canonicalCenterRoot,canonicalChildren,CanonicalBranchNode.forcedLeaf]
    omega
  have nd : [a,b,c,h].Nodup := by
    have distinct : ([a,b,c,h].map (fun u => (source u).atom)).Nodup := by
      cases right <;> simp [aid,bid,cid,hid,incoming,start,PartnerDonorBranches.tether] <;> omega
    exact distinct.of_map _
  have members : [a,b,c,h] ⊆ children t := by simpa using And.intro am (And.intro bm (And.intro cm hm))
  obtain ⟨l,perm,sub⟩ := List.subperm_iff.mp (nd.subperm members)
  have eq := sub.eq_of_length_le (by have := perm.length_eq; change l.length ≤ 4; omega)
  let view : View := ⟨m,t,p⟩
  have size := (sizes n high right j).1
  change m.atomCount = _ at size
  have result := direct_order (v := view) (k := n+4) (j := n+3-j.val)
    (by change n+4+1 ≤ 2*m.atomCount+3; omega) (ss := children t) rfl (eq ▸ perm.symm)
    (by omega) pa pb pc ax by' cz hh
  exact ⟨t,built,by simpa [View.full?,view,p,openOrder,aid,bid,cid,hid] using result⟩

end CappedDicationOrder
assert_kernel_only CappedDicationOrder.donor_order
