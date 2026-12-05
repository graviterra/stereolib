import CyclicOximeBondReturn

namespace CyclicOximeCircuitBonds
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCoreCopies RingReturnWalk
open RingReturnItinerary RingReturnJunction CyclicOximeBondReturn
open private singles singles_iff single_copies copies from PartnerDonorBranches
open private canonical_single from PartnerHydrogenLeaves
open private child from TetraStereo.Engine.RingEndocyclicCoreCut

private theorem root_expansion {m : RawMolecule} {d : Nat} {ns : List Nat} (away : d ∉ ns)
    (bonds : (PartnerDonorBranches.inventory m d).Perm (singles ns)) :
    (m.canonicalChildren (canonicalCenterRoot d)).Perm (ns.map (nextNode (canonicalCenterRoot d))) := by
  let root := canonicalCenterRoot d
  have orders (a : Nat) (ha : a ∈ ns) : m.canonicalBondOrder root a = 1 := by
    apply canonical_single
    apply PartnerDonorBranches.local_order m d a 1 (fun eq => away (eq.symm ▸ ha))
    · exact bonds.mem_iff.mpr ((singles_iff ..).mpr ⟨ha,rfl⟩)
    · intro w hw
      exact ((singles_iff ..).mp (bonds.mem_iff.mp hw)).2
  have kids := PartnerDonorBranches.children_from_inventory m root _ rfl bonds
  rw [single_copies _ _ _ orders] at kids
  have noParent : (root.parent,0) ∉ ns.map (fun a => (a,0)) := by simpa [root,canonicalCenterRoot] using away
  simpa [List.erase_of_not_mem noParent,List.map_map,Function.comp_def,nextNode] using kids

private theorem root_selects {d u a : Nat} (ne : a ≠ d) :
    selects u (nextNode (canonicalCenterRoot d) a) = (a == u) := by
  simp [selects,nextNode,child,canonicalCenterRoot,ne,CanonicalBranchNode.forcedLeaf]

/-- At the imine the incoming single bond was erased when the occurrence
was built. Every copy on the exocyclic N bond has the nitrogen's physical
ID. Its multiplicity cannot create a second carbon incidence. -/
private theorem imine_rays {m : RawMolecule} {p : CanonicalBranchNode} {v n : Nat}
    (live : p.provenance = .realAtom) (newV : v ∉ p.history)
    (bonds : (PartnerDonorBranches.inventory m p.atom).Perm [(p.parent,1),(v,1),(n,2)])
    (ids : [p.atom,p.parent,v,n].Nodup) :
    (m.canonicalChildren p).filter (selects p.parent) = [] ∧
    (m.canonicalChildren p).filter (selects v) = [nextNode p v] := by
  have diff := ids
  simp only [List.nodup_cons,List.mem_cons,not_or] at diff
  have order (a : Nat) (which : a = p.parent ∨ a = v) : m.canonicalBondOrder p a = 1 := by
    apply canonical_single
    apply PartnerDonorBranches.local_order _ _ _ _ (by rcases which with rfl|rfl <;> tauto)
    · apply bonds.mem_iff.mpr
      rcases which with rfl|rfl <;> simp
    · intro w hw
      have e := bonds.mem_iff.mp hw
      simp only [List.mem_cons,Prod.mk.injEq] at e
      rcases which with rfl|rfl <;> tauto
  have kids := PartnerDonorBranches.children_from_inventory m p _ (by simp [CanonicalBranchNode.forcedLeaf,live]) bonds
  have k1 := order _ (Or.inl rfl)
  have k2 := order _ (Or.inr rfl)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,copies,k1,k2] at kids
  simp only [show List.range 1 = [0] by rfl,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.erase_cons_head] at kids
  change (m.canonicalChildren p).Perm
    (nextNode p v :: ((List.range (m.canonicalBondOrder p n)).map (fun idx => (n,idx))).map (child p)) at kids
  have drop (a : Nat) (ne : n ≠ a) :
      ((((List.range (m.canonicalBondOrder p n)).map (fun idx => (n,idx))).map (child p)).filter
        (selects a)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨pair,h,rfl⟩ := List.mem_map.mp hx
    obtain ⟨idx,_,rfl⟩ := List.mem_map.mp h
    simp [selects,child,ne]
  have yes : selects v (nextNode p v) = true := by simp [selects,nextNode,child,newV,CanonicalBranchNode.forcedLeaf]
  have no : selects p.parent (nextNode p v) = false := by
    have ne : v ≠ p.parent := by tauto
    simp [selects,nextNode,child,ne]
  have d1 := kids.filter (selects p.parent)
  have d2 := kids.filter (selects v)
  rw [List.filter_cons_of_neg (by simp [no]),drop _ (by tauto)] at d1
  rw [List.filter_cons_of_pos yes,drop _ (by tauto)] at d2
  exact ⟨(List.Perm.nil_eq d1.symm).symm,List.perm_singleton.mp d2⟩

/-- The previous carbon at the imine, computed from the numbered physical itinerary. -/
def previous (u : Nat) (us : List Nat) := us.foldl (fun _ a => a) u

theorem previous_eq (p : CanonicalBranchNode) (xs : List Nat) :
    (through p xs).atom = xs.foldl (fun _ a => a) p.atom := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih => exact ih (nextNode p a)

/-- Raw chemical specification. The interior lists give the two arms in
traversal order. The written single and double bond tables at the two
junctions are exhaustive. All predicates refer to physical atoms or bonds. -/
structure Ring (m : RawMolecule) (d i u : Nat) (us : List Nat) (v : Nat) (vs : List Nat)
    (other pendant hydrogen nitrogen : Nat) : Prop where
  inRange : d < m.atomCount
  admitted : m.StereochemicalAdmissible
  outward : Arm m d (u::us) i
  homeward : Arm m i (v::vs) d
  simple : ((d :: u :: us) ++ i :: v :: vs).Nodup
  equal : us.length = vs.length
  donor : (PartnerDonorBranches.inventory m d).Perm (singles [u,other,pendant,hydrogen])
  donorIDs : [d,u,other,pendant,hydrogen].Nodup
  donorZ : [d,u,other,pendant,hydrogen].map m.atomZAt = [6,6,6,6,1]
  imine : (PartnerDonorBranches.inventory m i).Perm [(previous u us,1),(v,1),(nitrogen,2)]
  imineIDs : [i,previous u us,v,nitrogen].Nodup
  nitrogenZ : m.atomZAt nitrogen = 7

theorem circuit {m d i u us v vs o l h n} (s : Ring m d i u us v vs o l h n) :
    Circuit m d i u us v vs := by
  let r := canonicalCenterRoot d
  let p := finish r (u::us) i
  let ns := [u,o,l,h]
  have unique := List.nodup_cons.mp s.donorIDs
  have raw := root_expansion unique.1 s.donor
  have z := s.donorZ
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at z
  have parent : p.parent = previous u us := previous_eq (nextNode r u) us
  have nd := List.nodup_append'.mp s.simple
  have sep := List.disjoint_left.mp nd.2.2
  have real : p.provenance = .realAtom := by
    apply fresh
    exact ⟨fun hi => sep (List.mem_cons_of_mem _ hi) List.mem_cons_self,
      fun hi => sep List.mem_cons_self (List.mem_singleton.mp hi ▸ List.mem_cons_self)⟩
  have newV : v ∉ p.history := by
    change v ∉ i :: (through r (u::us)).history
    rw [history]
    intro hit
    have inB : v ∈ i :: v :: vs := by simp
    rcases List.mem_cons.mp hit with e | inPath
    · exact (List.nodup_cons.mp nd.2.1).1 (e ▸ List.mem_cons_self)
    · rcases List.mem_append.mp inPath with inside | root
      · exact sep (List.mem_cons_of_mem _ (List.mem_reverse.mp inside)) inB
      · exact sep (List.mem_singleton.mp root ▸ List.mem_cons_self) inB
  have ax := imine_rays (m := m) (p := p) (n := n) real newV (parent ▸ s.imine) (parent ▸ s.imineIDs)
  refine ⟨s.inRange,s.admitted,z.1,s.outward,s.homeward,s.simple,s.equal,?_,?_,?_,ax.1,ax.2⟩
  · have all := raw.filter (selects u)
    have ne := s.donorIDs
    simp only [List.nodup_cons,List.mem_cons,not_or] at ne
    apply List.perm_singleton.mp
    simpa [root_selects (a := u) (by tauto : u ≠ d),root_selects (a := o) (by tauto : o ≠ d),
      root_selects (a := l) (by tauto : l ≠ d),root_selects (a := h) (by tauto : h ≠ d),
      show o ≠ u by tauto,show l ≠ u by tauto,show h ≠ u by tauto] using all
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (raw.mem_iff.mp hx)
    have ne : a ≠ d := fun e => unique.1 (e ▸ ha)
    simp [nextNode,child,canonicalCenterRoot,ne,canonicalRule1aLabelAuthoritative?]
  · simpa [z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,nextNode,child] using raw.map (fun x => m.atomZAt x.atom)

end CyclicOximeCircuitBonds
assert_kernel_only CyclicOximeCircuitBonds.circuit
