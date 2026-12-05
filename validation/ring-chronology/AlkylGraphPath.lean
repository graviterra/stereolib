import AlkylCutLength

/-! Derive straight-alkyl Rule 1a comparison from the written graph, at
any donor, including a donor in a polycyclic molecule. -/
namespace AlkylGraphPath
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RawRingClosure
open AlkylCutLength ExpandedMethylene MethyleneOpening OpeningPriorityCertificate RingRationalLigand
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private forward_children from PartnerNuclearLayers
open private Position descend leaf from ExpandedMethylene
open private select from PartnerMethyleneWalk
open private all_sources from TetraStereo.Engine.RingValenceLeaves
open private canonicalCopiesForBond flatMap_canonicalCopies_length_le incidentBondOrderSum_eq_sum
  eraseCanonicalParentCopy_length_lt_of_mem child_parent_copy_mem_rawCopies
  from TetraStereo.OneCenter.CIPAuthoritativeValenceBondingNumber
open private total_after_expansion from PartnerDonorBranches

/-- The itinerary and local valences are checked before hydrogen expansion.
The remainder of the molecular graph is unrestricted by this record. -/
structure Arm (m : RawMolecule) (root : Nat) where
  spacers : List Nat
  tip : Nat
  simple : (root :: spacers ++ [tip]).Nodup
  edges : (root :: spacers ++ [tip]).IsChain (Linked m)
  carbon : ∀ a ∈ spacers ++ [tip], m.atomAt? a = some (.aliphatic .C)
  internal : ∀ a ∈ spacers, m.incidentBondOrderSum a = 2
  terminal : m.incidentBondOrderSum tip = 1

private theorem position_at_tip {m : RawMolecule} {tip : Nat} (sp : List Nat)
    {c dst : RingDonorCentroid.Cursor} {gen p}
    (built : RingCoreCopies.occurrenceTree? m.withExplicitHydrogens gen p = some c.tree)
    (old : p.atom < m.atomCount) (hist : ∀ i ∈ p.history, i < m.atomCount)
    (inside : ∀ i ∈ sp ++ [tip], i < m.atomCount)
    (walk : RingTwoSidedDonors.follow? (sp ++ [tip]) c = some dst) :
    Position m dst.tree ∧ (source dst.tree).atom = tip := by
  induction sp generalizing c gen p with
  | nil =>
    obtain ⟨u,mem,atTip,real,tail⟩ := select walk
    have eq : c.enter u = dst := Option.some.inj tail
    subst dst
    exact ⟨descend built old hist mem real (atTip ▸ inside tip (by simp)),atTip⟩
  | cons a xs ih =>
    obtain ⟨u,mem,atom,real,tail⟩ := select walk
    have small := atom ▸ inside a (by simp)
    have pos := descend built old hist mem real small
    obtain ⟨builtU,_,_,_,histU⟩ := pos
    exact ih (c := c.enter u) builtU.choose_spec small histU
      (fun i hi => inside i (List.mem_cons_of_mem _ hi)) tail

private theorem carbonZ {m : RawMolecule} {a} (look : m.atomAt? a = some (.aliphatic .C)) :
    m.withExplicitHydrogens.atomZAt a = 6 := by
  simp [atomZAt,m.withExplicitHydrogens_atomAt?_of_lt _ _ look,materializedAtomSpec,AtomSpec.aliphatic,Element.atomicNumber]

private theorem methyl {m : RawMolecule} (ad : m.Admissible) {t} (pos : Position m t)
    (look : m.atomAt? (source t).atom = some (.aliphatic .C)) (used : m.incidentBondOrderSum (source t).atom = 1) :
    Alkyl m.withExplicitHydrogens 0 (forwardTree t) := by
  let p := source t
  let out := m.withExplicitHydrogens
  have old : p.atom < m.atomCount := listGet?_eq_some_implies_lt _ _ _ look
  have booked : m.hydrogenCountAt p.atom = 3 := by
    change m.hydrogenCountAt (source t).atom = 3
    simp only [hydrogenCountAt,look,used]
    rfl
  obtain ⟨built,⟨par,inc⟩,live,prev,history⟩ := pos
  have ex := PartnerRootTotal.expansion_admissible m ad
  have head : p.history.head? = some p.atom := by rw [out.canonicalChildren_history _ _ inc]; rfl
  have size := (flatMap_canonicalCopies_length_le out p head ex.1 ex.2 out.bonds (fun _ h => h)).trans_eq
    (incidentBondOrderSum_eq_sum out p.atom).symm
  have less : (out.canonicalChildCopies p).length < (out.bonds.flatMap (canonicalCopiesForBond out p)).length :=
    eraseCanonicalParentCopy_length_lt_of_mem p.parent _ (child_parent_copy_mem_rawCopies ex.1 ex.2 inc)
  have val : out.incidentBondOrderSum p.atom = 4 := by rw [total_after_expansion _ _ old,booked]; change m.incidentBondOrderSum (source t).atom + 3 = 4; omega
  have len := congrArg List.length (all_sources built.choose_spec)
  simp only [List.length_map] at len
  have w : (out.canonicalChildren p).length = (out.canonicalChildCopies p).length := by
    simp [canonicalChildren,CanonicalBranchNode.forcedLeaf,p,live]
  have bound : (children t).length ≤ 3 := by change (children t).length = (out.canonicalChildren p).length at len; omega
  obtain ⟨h,hm,ha,hH⟩ := leaf ad built.choose_spec live old prev history 0 (by change 0 < m.hydrogenCountAt p.atom; omega)
  obtain ⟨i,im,ia,iH⟩ := leaf ad built.choose_spec live old prev history 1 (by change 1 < m.hydrogenCountAt p.atom; omega)
  obtain ⟨j,jm,ja,jH⟩ := leaf ad built.choose_spec live old prev history 2 (by change 2 < m.hydrogenCountAt p.atom; omega)
  have nd : [h,i,j].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
    dsimp [hydrogen] at ha ia ja
    exact ⟨⟨fun e => by rw [e,ia] at ha; omega,fun e => by rw [e,ja] at ha; omega⟩,
      ⟨fun e => by rw [e,ja] at ia; omega,by simp⟩⟩
  have contained : [h,i,j] ⊆ children t := by simpa using And.intro hm (And.intro im jm)
  obtain ⟨l,perm,sl⟩ := List.subperm_iff.mp (nd.subperm contained)
  have same := sl.eq_of_length_le (by have := perm.length_eq; change l.length ≤ 3; omega)
  have order : (children t).Perm [h,i,j] := same ▸ perm.symm
  cases t with
  | node q cs =>
    exact ⟨q.atom,_,forwardTree h,forwardTree i,forwardTree j,
      by simp [peel?,forwardTree,forward_children,children],carbonZ look,order.map forwardTree,hH,iH,jH⟩

/-- The production root tree contains the arm at its physical attachment,
with exactly the written number of methylene spacers and a methyl tip. -/
theorem realized {m : RawMolecule} {root} (ad : m.Admissible) (rootIn : root < m.atomCount) (arm : Arm m root) :
    ∃ t u, RingCoreCopies.occurrenceTree? m.withExplicitHydrogens (m.withExplicitHydrogens.atomCount+2)
      (canonicalCenterRoot root) = some t ∧ u ∈ children t ∧
      (source u).atom = arm.spacers.headD arm.tip ∧
      Alkyl m.withExplicitHydrogens arm.spacers.length (forwardTree u) := by
  obtain ⟨sp,tip,simple,edges,carbon,internal,terminal⟩ := arm
  have inside (i) (h : i ∈ sp ++ [tip]) : i < m.atomCount := listGet?_eq_some_implies_lt _ _ _ (carbon i h)
  have expanded : root < m.withExplicitHydrogens.atomCount := by
    rw [RawExpandedIntakeConstruction.withExplicitHydrogens_atomCount_eq_sum]; omega
  have lifted := edges.imp (fun _ _ ⟨e,he,con⟩ => (⟨e,m.withExplicitHydrogens_oldBond_mem _ he,con⟩ : Linked m.withExplicitHydrogens _ _))
  obtain ⟨t,dst,built,walk,_,_⟩ := CappedDonorPaths.in_tree (PartnerRootTotal.expansion_admissible m ad) expanded _ simple lifted
  have ⟨pos,atTip⟩ := position_at_tip sp (c := ⟨t,none⟩) built rootIn (by simpa [canonicalCenterRoot] using rootIn) inside walk
  have tipC := carbon tip (by simp)
  have ends := methyl ad pos (atTip ▸ tipC) (atTip ▸ terminal)
  cases sp with
  | nil =>
    obtain ⟨u,mem,atom,_,tail⟩ := select walk
    have eq : (⟨t,none⟩ : RingDonorCentroid.Cursor).enter u = dst := Option.some.inj tail
    subst dst
    exact ⟨t,u,built,mem,atom,ends⟩
  | cons i xs =>
    have good (a) (mem : a ∈ i :: xs) : Spacer m a := by
      have h := List.mem_append_left [tip] mem
      refine ⟨inside a h,?_,internal a mem,carbonZ (carbon a h)⟩
      simp only [hydrogenCountAt,carbon a h,internal a mem]
      rfl
    obtain ⟨u,mem,atom,peels⟩ := ExpandedMethylene.path ad built rootIn good (inside tip (by simp)) (carbonZ tipC) walk
    obtain ⟨a,cs,h,j,k,last,z,order,hH,jH,kH⟩ := ends
    exact ⟨t,u,built,mem,atom,a,cs,h,j,k,peels.trans (Option.some.inj last ▸ rfl),z,order,hH,jH,kH⟩

/-- Derive the complete comparison on the two neighbours of the same
production root from the two written paths alone, at every depth. -/
theorem compare_arms {m : RawMolecule} {root} (ad : m.Admissible) (rootIn : root < m.atomCount)
    (a b : Arm m root) :
    ∃ t u v, RingCoreCopies.occurrenceTree? m.withExplicitHydrogens (m.withExplicitHydrogens.atomCount+2)
      (canonicalCenterRoot root) = some t ∧ u ∈ children t ∧ v ∈ children t ∧
      (source u).atom = a.spacers.headD a.tip ∧ (source v).atom = b.spacers.headD b.tip ∧
      ∀ d, compareTable (nuclear m.withExplicitHydrogens d (forwardTree u))
        (nuclear m.withExplicitHydrogens d (forwardTree v)) =
        if d ≤ min a.spacers.length b.spacers.length then .eq else compare a.spacers.length b.spacers.length := by
  obtain ⟨t,u,built,um,ua,us⟩ := realized ad rootIn a
  obtain ⟨t',v,built',vm,va,vs⟩ := realized ad rootIn b
  have eq := Option.some.inj (built.symm.trans built')
  subst t'
  exact ⟨t,u,v,built,um,vm,ua,va,compare_lengths us vs⟩

end AlkylGraphPath
assert_kernel_only AlkylGraphPath.realized
assert_kernel_only AlkylGraphPath.compare_arms
