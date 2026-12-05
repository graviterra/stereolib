import CappedForkRows
import MethyleneOpening

/-! Recognition of an ordinary methylene in a fully expanded production tree. -/
namespace ExpandedMethylene
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule PartnerHydrogenInventory
open CappedBondInventory MethyleneOpening PartnerHydrogenLeaves
open private emitted_range from PartnerHydrogenChildren
open private target_singleton allocated_shape touches from PartnerHydrogenLeaves
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private forward_children from PartnerNuclearLayers
open private isH spacer next? from MethyleneOpening
open private select from PartnerMethyleneWalk
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private child_tree from TetraStereo.Engine.RingInteriorCarbonRanks
open private tree_root from TetraStereo.Engine.RingRawForkExchange
open private canonicalCopiesForBond flatMap_canonicalCopies_length_le incidentBondOrderSum_eq_sum
  eraseCanonicalParentCopy_length_lt_of_mem child_parent_copy_mem_rawCopies
  from TetraStereo.OneCenter.CIPAuthoritativeValenceBondingNumber
open private total_after_expansion from PartnerDonorBranches

def hydrogen (m : RawMolecule) (v j : Nat) := m.atomCount+((schedule m).take v).sum+j

/-- Each scheduled hydrogen has exactly one incident physical bond. -/
theorem slot {m : RawMolecule} (well : m.WellFormed) {v j} (old : v < m.atomCount)
    (booked : j < m.hydrogenCountAt v) :
    m.withExplicitHydrogens.bonds.filter (touches (hydrogen m v j)) =
      [⟨v,hydrogen m v j,.single⟩] := by
  let k := m.atomCount
  let h := hydrogen m v j
  let hs := schedule m
  let edge : RawBond := ⟨v,h,.single⟩
  have length : hs.length = k := by simp [hs,k,schedule]
  have count : hs.getD v 0 = m.hydrogenCountAt v := by
    simp [hs,schedule,List.getD_eq_getElem?_getD,old]
  have fresh : k ≤ h := by dsimp [h,hydrogen,k]; omega
  have mem : edge ∈ allocated 0 k hs := by
    have hit := owner_batch hs 0 k v (by omega)
    simp only [Nat.zero_add,count] at hit
    have present : edge ∈ (allocated 0 k hs).filter (fun e => e.source == v) :=
      hit ▸ List.mem_map.mpr ⟨j,List.mem_range.mpr booked,rfl⟩
    exact (List.mem_filter.mp present).1
  have oldClear : m.bonds.filter (touches h) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have ⟨l,r,_⟩ := well e he
    change m.atomCount ≤ h at fresh
    simp [touches,show e.source ≠ h by omega,show e.target ≠ h by omega]
  have same : (allocated 0 k hs).filter (touches h) = [edge] := by
    have nd : ((allocated 0 k hs).map RawBond.target).Nodup := by rw [allocated_targets]; exact List.nodup_range' 1
    rw [← target_singleton _ edge nd mem]
    apply List.filter_congr
    intro e he
    have a := (allocated_shape _ _ _ he).1
    simp [touches,edge,show e.source ≠ h by omega]
  have p := expansion_bonds m
  rw [List.range_eq_range',emitted_range,← List.range_eq_range'] at p
  have q := p.filter (touches h)
  change List.Perm _ ((m.bonds ++ allocated 0 k hs).filter _) at q
  rw [List.filter_append,oldClear,same,List.nil_append] at q
  exact List.perm_singleton.mp q

private theorem leaf {m : RawMolecule} (ad : m.Admissible) {p : CanonicalBranchNode} {gen t}
    (built : RingCoreCopies.occurrenceTree? m.withExplicitHydrogens gen p = some t)
    (live : p.provenance = .realAtom) (old : p.atom < m.atomCount) (prev : p.parent < m.atomCount)
    (heavy : ∀ i ∈ p.history, i < m.atomCount) (j : Nat) (booked : j < m.hydrogenCountAt p.atom) :
    ∃ u ∈ children t, (source u).atom = hydrogen m p.atom j ∧ isH m.withExplicitHydrogens (forwardTree u) = true := by
  let h := hydrogen m p.atom j
  let q : CanonicalBranchNode := ⟨h,p.atom,h::p.history,.realAtom⟩
  have fresh : m.atomCount ≤ h := by dsimp [h,hydrogen]; omega
  have inc := slot ad.1 old booked
  have atH := pendant_child _ p h (by simp [CanonicalBranchNode.forcedLeaf,live]) (by omega) (by omega)
    (fun mem => Nat.not_lt_of_ge fresh (heavy _ mem)) inc
  have member : q ∈ m.withExplicitHydrogens.canonicalChildren p :=
    List.mem_of_mem_filter (atH ▸ List.mem_cons_self)
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp ((all_sources built).symm ▸ member)
  obtain ⟨_,_,sub⟩ := child_tree built hu
  have empty := all_sources sub
  rw [eq,pendant_ends _ p.atom h _ (by omega) inc] at empty
  have hz := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le m h fresh
    (by have hh := List.mem_filter.mp (inc ▸ List.mem_cons_self); exact ((PartnerRootTotal.expansion_admissible _ ad).1 _ hh.1).2.1)
  have z : m.withExplicitHydrogens.atomZAt h = 1 := by simp [atomZAt,hz,AtomSpec.aliphatic,Element.atomicNumber]
  refine ⟨u,hu,congrArg CanonicalBranchNode.atom eq,?_⟩
  cases u with
  | node node cs =>
    have en : cs.toList = [] := List.map_eq_nil_iff.mp empty
    change node = q at eq
    simp [forwardTree,forward_children,en,isH,eq,q,z]

private theorem recognize {m : RawMolecule} {a : Nat} {kids : List RingEndocyclicCoreCut.Tree} {u h j}
    (six : m.atomZAt a = 6) (perm : kids.Perm [u,h,j])
    (one : isH m h = true) (two : isH m j = true) (carbon : isH m u = false) :
    next? m (.node a kids) = some u := by
  have hit : [u,h,j] ∈ kids.permutations' := List.mem_permutations'.mpr perm.symm
  obtain ⟨xs,found⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨_,hit,by simp [spacer,one,two]⟩ : (kids.permutations'.find? (spacer m)).isSome)
  have test := List.find?_some found
  have keep := (List.mem_permutations'.mp (List.mem_of_find?_eq_some found)).trans perm
  have present : u ∈ xs := keep.mem_iff.mpr List.mem_cons_self
  rcases xs with _|⟨v,_|⟨x,_|⟨y,_|⟨w,ws⟩⟩⟩⟩ <;> simp [spacer] at test
  have same : v = u := by simp only [List.mem_cons] at present; grind
  simp [next?,six,found,same]

/-- From the real heavy continuation, two booked hydrogens and the saturated
valence, recover the next carbon via the production spacer recognizer. -/
theorem next_carbon {m : RawMolecule} (ad : m.Admissible) {p par : CanonicalBranchNode} {gen t u}
    (built : RingCoreCopies.occurrenceTree? m.withExplicitHydrogens gen p = some t)
    (incoming : p ∈ m.withExplicitHydrogens.canonicalChildren par) (live : p.provenance = .realAtom)
    (old : p.atom < m.atomCount) (prev : p.parent < m.atomCount) (heavy : ∀ i ∈ p.history, i < m.atomCount)
    (booked : m.hydrogenCountAt p.atom = 2) (used : m.incidentBondOrderSum p.atom = 2)
    (six : m.withExplicitHydrogens.atomZAt p.atom = 6) (mem : u ∈ children t)
    (within : (source u).atom < m.atomCount) (nextSix : m.withExplicitHydrogens.atomZAt (source u).atom = 6) :
    next? m.withExplicitHydrogens (forwardTree t) = some (forwardTree u) := by
  let out := m.withExplicitHydrogens
  have ex := PartnerRootTotal.expansion_admissible m ad
  have head : p.history.head? = some p.atom := by rw [out.canonicalChildren_history _ _ incoming]; rfl
  have size := (flatMap_canonicalCopies_length_le out p head ex.1 ex.2 out.bonds (fun _ h => h)).trans_eq
    (incidentBondOrderSum_eq_sum out p.atom).symm
  have erased := eraseCanonicalParentCopy_length_lt_of_mem p.parent _ (child_parent_copy_mem_rawCopies ex.1 ex.2 incoming)
  have lt : (out.canonicalChildCopies p).length < (out.bonds.flatMap (canonicalCopiesForBond out p)).length := erased
  have val : out.incidentBondOrderSum p.atom = 4 := by rw [total_after_expansion _ _ old,used,booked]
  have len := congrArg List.length (all_sources built)
  have bound : (children t).length ≤ 3 := by
    simp only [List.length_map] at len
    change (children t).length = (out.canonicalChildren p).length at len
    have z : (out.canonicalChildren p).length = (out.canonicalChildCopies p).length := by
      simp [canonicalChildren,CanonicalBranchNode.forcedLeaf,live]
    omega
  obtain ⟨h,hm,hi,hH⟩ := leaf ad built live old prev heavy 0 (by omega)
  obtain ⟨j,jm,ji,jH⟩ := leaf ad built live old prev heavy 1 (by omega)
  have nd : [u,h,j].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
    dsimp [hydrogen] at hi ji
    exact ⟨⟨fun e => by rw [e,hi] at within; omega,fun e => by rw [e,ji] at within; omega⟩,
      ⟨fun e => by rw [e,ji] at hi; omega,by simp⟩⟩
  have sub : [u,h,j] ⊆ children t := by simpa using And.intro mem (And.intro hm jm)
  obtain ⟨l,perm,sl⟩ := List.subperm_iff.mp (nd.subperm sub)
  have same := sl.eq_of_length_le (by have := perm.length_eq; change l.length ≤ 3; omega)
  have order : (children t).Perm [u,h,j] := same ▸ perm.symm
  have no : isH out (forwardTree u) = false := by cases u; dsimp only [source] at nextSix; simp [out,isH,forwardTree,nextSix]
  cases t with
  | node q cs =>
    have eq : q = p := tree_root built
    simp only [forwardTree,forward_children]
    exact recognize (eq ▸ six) (order.map forwardTree) hH jH no

structure Spacer (m : RawMolecule) (a : Nat) : Prop where
  inside : a < m.atomCount
  booked : m.hydrogenCountAt a = 2
  used : m.incidentBondOrderSum a = 2
  carbon : m.withExplicitHydrogens.atomZAt a = 6

private structure Position (m : RawMolecule) (t : CanonicalSourceTree) : Prop where
  built : ∃ gen, RingCoreCopies.occurrenceTree? m.withExplicitHydrogens gen (source t) = some t
  incoming : ∃ par, source t ∈ m.withExplicitHydrogens.canonicalChildren par
  live : (source t).provenance = .realAtom
  prev : (source t).parent < m.atomCount
  history : ∀ i ∈ (source t).history, i < m.atomCount

private theorem descend {m : RawMolecule} {t u} {p : CanonicalBranchNode} {gen}
    (built : RingCoreCopies.occurrenceTree? m.withExplicitHydrogens gen p = some t)
    (old : p.atom < m.atomCount) (hist : ∀ i ∈ p.history, i < m.atomCount)
    (mem : u ∈ children t) (real : (source u).provenance = .realAtom) (small : (source u).atom < m.atomCount) :
    Position m u := by
  obtain ⟨k,entry,sub⟩ := child_tree built mem
  refine ⟨⟨k,sub⟩,⟨p,entry⟩,real,?_,?_⟩
  · rwa [m.withExplicitHydrogens.canonicalChildren_parent_eq p _ entry]
  · rw [m.withExplicitHydrogens.canonicalChildren_history _ _ entry]
    intro i h
    rcases List.mem_cons.mp h with rfl|h
    · exact small
    · exact hist i h

private theorem peel_walk {m : RawMolecule} (ad : m.Admissible) (rest : List Nat)
    {c dst : RingDonorCentroid.Cursor} {tip} (pos : Position m c.tree)
    (here : Spacer m (source c.tree).atom) (good : ∀ i ∈ rest, Spacer m i)
    (endIn : tip < m.atomCount) (endZ : m.withExplicitHydrogens.atomZAt tip = 6)
    (walk : RingTwoSidedDonors.follow? (rest++[tip]) c = some dst) :
    peel? m.withExplicitHydrogens (rest.length+1) (forwardTree c.tree) = some (forwardTree dst.tree) := by
  induction rest generalizing c with
  | nil =>
    obtain ⟨u,mem,atom,_,last⟩ := select walk
    have eq : c.enter u = dst := Option.some.inj last
    have step := next_carbon ad pos.built.choose_spec pos.incoming.choose_spec pos.live here.inside pos.prev
      pos.history here.booked here.used here.carbon mem (atom ▸ endIn) (atom ▸ endZ)
    exact (show _ = _ from by
      simp only [List.length_nil,peel?,step,Option.bind_some]
      rw [← eq]; rfl)
  | cons a xs ih =>
    obtain ⟨u,mem,atom,real,tail⟩ := select walk
    have next := good a List.mem_cons_self
    rw [← atom] at next
    have ready := descend pos.built.choose_spec here.inside pos.history mem real next.inside
    have step := next_carbon ad pos.built.choose_spec pos.incoming.choose_spec pos.live here.inside pos.prev
      pos.history here.booked here.used here.carbon mem next.inside next.carbon
    simp only [List.length_cons,peel?,step,Option.bind_some]
    exact ih ready next (fun i hi => good i (List.mem_cons_of_mem _ hi)) tail

/-- For any successfully walked itinerary whose interior atoms satisfy
the written methylene counts, the local recognizer recovers the same tip. -/
theorem path {m : RawMolecule} (ad : m.Admissible) {root : Nat} {t dst i tip tail}
    (built : RingCoreCopies.occurrenceTree? m.withExplicitHydrogens (m.withExplicitHydrogens.atomCount+2)
      (canonicalCenterRoot root) = some t) (rootIn : root < m.atomCount)
    (good : ∀ a ∈ i::tail, Spacer m a) (endIn : tip < m.atomCount)
    (endZ : m.withExplicitHydrogens.atomZAt tip = 6)
    (walk : RingTwoSidedDonors.follow? ((i::tail)++[tip]) ⟨t,none⟩ = some dst) :
    ∃ u ∈ children t, (source u).atom = i ∧
      peel? m.withExplicitHydrogens (i::tail).length (forwardTree u) = some (forwardTree dst.tree) := by
  obtain ⟨u,mem,atom,real,rest⟩ := select walk
  have here := good i List.mem_cons_self
  rw [← atom] at here
  have pos := descend built rootIn (by simpa [canonicalCenterRoot] using rootIn) mem real here.inside
  exact ⟨u,mem,atom,peel_walk ad tail pos here (fun a ha => good a (List.mem_cons_of_mem _ ha)) endIn endZ rest⟩

end ExpandedMethylene
assert_kernel_only ExpandedMethylene.slot
assert_kernel_only ExpandedMethylene.next_carbon
assert_kernel_only ExpandedMethylene.path
