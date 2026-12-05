import PartnerCopyCorridor

/-! Identify each methylene on the two donor corridors by hydrogen ownership,
the unique real continuation and the molecular valence bound. -/
namespace PartnerMethyleneWalk
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingRationalLigand
open PartnerRingTopology PartnerHydrogenInventory PartnerProjectedPaths PartnerCopyCorridor PartnerLocalPrefix
open AuthoritativeCIPMoleculeCursorRanking AuthoritativeCIPCursorSupport
open private source children cut comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private canonicalCopiesForBond flatMap_canonicalCopies_length_le incidentBondOrderSum_eq_sum
  eraseCanonicalParentCopy_length_lt_of_mem child_parent_copy_mem_rawCopies
  from TetraStereo.OneCenter.CIPAuthoritativeValenceBondingNumber
open private Block.counts from PartnerHydrogenInventory
open private base_carbon from PartnerCopyForks
open private Label from PartnerCopyCorridor

def Spacer (n i : Nat) := 5 ≤ i ∧ i < 5+4*(n+4)+1

private theorem two (n : Nat) (once high : Bool) (i : Nat) (inRun : Spacer n i) :
    (counts n once high).getD i 0 = 2 := by
  obtain ⟨lo,hi⟩ := inRun
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  have inside : j < 4*(n+4)+1 := by omega
  simp [counts,blocks,Block.counts,List.getD_eq_getElem?_getD,List.replicate_succ (n := 1),
    show 5+j = j+5 by omega,List.getElem?_append_left,inside]

private theorem child_width {n once high par q} (g : CanonicalCenterTreeNode (molecularGraph n once high) 0 par)
    (mem : q ∈ (molecularGraph n once high).canonicalChildren par) :
    ((molecularGraph n once high).canonicalChildren q).length ≤ 3 := by
  let m := molecularGraph n once high
  have admit := PartnerRootTotal.admitted n once high
  have canon := (CanonicalCenterTreeNode.child g mem).history_head
  have size := (flatMap_canonicalCopies_length_le m q canon admit.1 admit.2 m.bonds (fun _ h => h)).trans_eq
    (incidentBondOrderSum_eq_sum m q.atom).symm
  have erased := eraseCanonicalParentCopy_length_lt_of_mem q.parent _ (child_parent_copy_mem_rawCopies admit.1 admit.2 mem)
  have less : (m.canonicalChildCopies q).length < (m.bonds.flatMap (canonicalCopiesForBond m q)).length := erased
  have val := PartnerRootTotal.valence_bound n once high q.atom (child_atom_lt_atomCount admit.1 mem)
  change (m.canonicalChildren q).length ≤ 3
  dsimp only [m] at less size ⊢
  unfold canonicalChildren
  split <;> simp only [List.length_map,List.length_nil] <;> omega

private theorem three {n once high p} (generated : CanonicalCenterTreeNode (molecularGraph n once high) 0 p)
    (pos : 0 < p.atom) : ((molecularGraph n once high).canonicalChildren p).length ≤ 3 := by
  cases generated with
  | root => contradiction
  | child g mem => exact child_width g mem

structure Ready (n : Nat) (once high : Bool) (t : CanonicalSourceTree) : Prop where
  view : View (molecularGraph n once high) t
  generated : CanonicalCenterTreeNode (molecularGraph n once high) 0 (source t)
  real : (source t).provenance = .realAtom
  heavyHistory : ∀ a ∈ (source t).history, a < 8*n+35
  heavyParent : (source t).parent < 8*n+35

private theorem select {c dst a xs} (run : RingTwoSidedDonors.follow? (a::xs) c = some dst) :
    ∃ u ∈ children c.tree, (source u).atom = a ∧ (source u).provenance = .realAtom ∧
      RingTwoSidedDonors.follow? xs (c.enter u) = some dst := by
  unfold RingTwoSidedDonors.follow? at run
  split at run <;> try contradiction
  rename_i u chosen
  have found := List.mem_filter.mp (chosen ▸ List.mem_cons_self :
    u ∈ (children c.tree).filter fun z => !(source z).forcedLeaf && (source z).atom == a)
  have hs := Bool.and_eq_true_iff.mp found.2
  exact ⟨u,found.1,eq_of_beq hs.2,real_of_forcedLeaf_eq_false (by simpa using hs.1),run⟩

private theorem descend {n once high t u} (ready : Ready n once high t) (mem : u ∈ children t)
    (real : (source u).provenance = .realAtom) (small : (source u).atom < 8*n+35) : Ready n once high u := by
  let m := molecularGraph n once high
  obtain ⟨⟨ret,_,perm⟩,kids⟩ := view_layout ready.view
  have raw := (List.mem_filter.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨_,mem,rfl⟩))).1
  refine ⟨kids u mem,.child ready.generated raw,real,?_,?_⟩
  · rw [m.canonicalChildren_history _ _ raw]
    intro a ha
    rcases List.mem_cons.mp ha with rfl|prev
    · exact small
    · exact ready.heavyHistory a prev
  · have parentId : (source u).parent = (source t).atom := by
      unfold canonicalChildren at raw
      split at raw <;> try contradiction
      obtain ⟨_,_,eq⟩ := List.mem_map.mp raw
      rw [← eq]
    rw [parentId]
    exact ready.heavyHistory _ (List.mem_of_head? ready.generated.history_head)

private theorem raw_hydrogen {n once high t} (ready : Ready n once high t) (old : (source t).atom < 8*n+35)
    (j : Nat) (slot : j < (counts n once high).getD (source t).atom 0) :
    let a := 8*n+35+((counts n once high).take (source t).atom).sum+j
    ∃ h ∈ children t, (source h).atom = a ∧ Label (molecularGraph n once high) h 1 ∧ children h = [] := by
  intro a
  let m := molecularGraph n once high
  let p := source t
  let q : CanonicalBranchNode := ⟨a,p.atom,a::p.history,.realAtom⟩
  obtain ⟨seen,ends,_,_⟩ := PartnerHydrogenLeaves.scheduled_reader n once high p j
    (by simp [p,CanonicalBranchNode.forcedLeaf,ready.real]) old ready.heavyParent ready.heavyHistory slot
    0 0 1 t
  have raw : q ∈ m.canonicalChildren p := List.mem_of_mem_filter (seen ▸ List.mem_cons_self)
  obtain ⟨⟨ret,retain,perm⟩,views⟩ := view_layout ready.view
  have entry := perm.mem_iff.mpr (List.mem_filter.mpr ⟨raw,retain q rfl⟩)
  obtain ⟨h,mem,hq⟩ := List.mem_map.mp entry
  have finite := child_atom_lt_atomCount (PartnerRootTotal.admitted n once high).1 raw
  have lookup := RawExpandedIntakeConstruction.atomAt?_eq_hydrogen_of_atomCount_le
    (PartnerDepth.Molecules.skeleton n once high) a (by rw [(heavy_counts ..).1]; dsimp [a]; omega) finite
  have z : m.atomZAt a = 1 := by
    simp [m,molecularGraph,atomZAt,lookup,AtomSpec.aliphatic,Element.atomicNumber]
  obtain ⟨⟨_,_,nodes⟩,_⟩ := view_layout (views h mem)
  rw [hq] at nodes
  change m.canonicalChildren q = [] at ends
  rw [ends] at nodes
  exact ⟨h,mem,by rw [hq],by change m.canonicalRule1aLabelAuthoritative? (source h) = _; rw [hq]; exact congrArg (fun x => some (⟨x,1⟩ : CIPAtomicLabel)) z,
    by simpa using nodes.length_eq⟩

/-- Every intermediate carbon on these paths has exactly the chosen heavy child
and its two explicit terminal hydrogens, in an arbitrary production order. -/
theorem step {n once high t u} (ready : Ready n once high t) (sp : Spacer n (source t).atom)
    (mem : u ∈ children t) (heavy : (source u).atom < 8*n+35) :
    Label (molecularGraph n once high) t 6 ∧ ∃ h j, (children t).Perm [u,h,j] ∧
      Label (molecularGraph n once high) h 1 ∧ children h = [] ∧
      Label (molecularGraph n once high) j 1 ∧ children j = [] := by
  obtain ⟨lo,hi⟩ := sp
  have old : (source t).atom < 8*n+35 := by omega
  have num := two n once high _ ⟨lo,hi⟩
  let first := 8*n+35+((counts n once high).take (source t).atom).sum
  obtain ⟨h,hm,hid,one,ends⟩ := raw_hydrogen ready old 0 (by omega)
  obtain ⟨j,jm,jid,one',ends'⟩ := raw_hydrogen ready old 1 (by omega)
  change (source h).atom = first+0 at hid
  change (source j).atom = first+1 at jid
  have nd : [u,h,j].Nodup := by
    have bound : 8*n+35 ≤ first := Nat.le_add_right _ _
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
    exact ⟨⟨fun e => by rw [e,hid] at heavy; omega,fun e => by rw [e,jid] at heavy; omega⟩,⟨fun e => by rw [e,jid] at hid; omega,by simp⟩⟩
  have sub : [u,h,j] ⊆ children t := by simpa using And.intro mem (And.intro hm jm)
  obtain ⟨l,perm,sl⟩ := List.subperm_iff.mp (nd.subperm sub)
  obtain ⟨⟨ret,_,order⟩,_⟩ := view_layout ready.view
  have len := order.length_eq
  have bound := (List.filter_sublist (p := ret) (l := (molecularGraph n once high).canonicalChildren (source t))).length_le
  have max := three ready.generated (by omega)
  have eq := sl.eq_of_length_le (by simp only [List.length_map] at len; have plen := perm.length_eq; change l.length ≤ 3; omega)
  have z := base_carbon n once high (by change (source t).atom < 7+4*(n+4); omega)
  exact ⟨by simp [Label,canonicalRule1aLabelAuthoritative?,ready.real,z],h,j,eq ▸ perm.symm,one,ends,one',ends'⟩

private theorem compose {m k l t u f} (first : Corridor m k t u) (last : Corridor m l u f) :
    Corridor m (k+l) t f := by
  induction first with
  | atFork => simpa using last
  | spacer c p _ h he j je ih =>
    simpa [Nat.succ_add] using Corridor.spacer c p (ih last) h he j je

private theorem one_step {n once high} {c : Cursor} {b a : CanonicalSourceTree}
    (ready : Ready n once high c.tree) (sp : Spacer n (source c.tree).atom) (prev : c.back = some b)
    (mem : a ∈ children c.tree) (heavy : (source a).atom < 8*n+35) :
    Corridor (molecularGraph n once high) 1 c.tree a ∧
    Corridor (molecularGraph n once high) 1 (cut c.tree a c.back) b := by
  obtain ⟨carbon,h,j,layout,hl,ends,jl,ends'⟩ := step ready sp mem heavy
  have reverse : (children (cut c.tree a c.back)).Perm [b,h,j] := by
    simpa [cut,children,prev] using (layout.erase a).cons b
  exact ⟨.spacer carbon layout (.atFork _) hl ends jl ends',
    .spacer carbon reverse (.atFork _) hl ends jl ends'⟩

/-- In either direction along a heavy itinerary, the directed cut contains
one methylene frame per intermediate atom. Both frames retain their H leaves. -/
theorem through {n once high} {c dst : Cursor} {b last} (xs : List Nat)
    (ready : Ready n once high c.tree) (sp : Spacer n (source c.tree).atom) (prev : c.back = some b)
    (inside : ∀ x ∈ xs, Spacer n x) (finalHeavy : last < 8*n+35)
    (walk : RingTwoSidedDonors.follow? (xs++[last]) c = some dst) :
    Ready n once high dst.tree ∧ Corridor (molecularGraph n once high) (xs.length+1) c.tree dst.tree ∧
    ∃ back, dst.back = some back ∧ Corridor (molecularGraph n once high) (xs.length+1) back b := by
  induction xs generalizing c b with
  | nil =>
    obtain ⟨u,mem,idU,real,rest⟩ := select walk
    have eq : c.enter u = dst := Option.some.inj rest
    subst dst
    have parts := one_step ready sp prev mem (idU.symm ▸ finalHeavy)
    exact ⟨descend ready mem real (idU.symm ▸ finalHeavy),parts.1,_,rfl,parts.2⟩
  | cons a xs ih =>
    obtain ⟨u,mem,idU,real,rest⟩ := select walk
    have fresh := inside a List.mem_cons_self
    have hi := fresh.2
    have heavy : (source u).atom < 8*n+35 := by rw [idU]; omega
    have h := one_step ready sp prev mem heavy
    obtain ⟨rd,front,back,backEq,rev⟩ := ih (c := c.enter u) (descend ready mem real heavy) (idU.symm ▸ fresh)
      rfl (fun x hx => inside x (List.mem_cons_of_mem _ hx)) rest
    exact ⟨rd,by simpa [Nat.add_comm 1] using compose h.1 front,back,backEq,compose rev h.2⟩

end PartnerMethyleneWalk
assert_kernel_only PartnerMethyleneWalk.through
