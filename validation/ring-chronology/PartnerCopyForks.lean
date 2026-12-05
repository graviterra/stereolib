import PartnerDecidingSphere

/-! The two carbon forks on the actual cuts of the shared-donor ring.
The two-sphere comparison depends only on the multiplicity of carbon children. -/
namespace PartnerCopyForks
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingDonorCentroid RingRationalLigand
open PartnerDepth.Molecules PartnerRingTopology PartnerHydrogenInventory PartnerDonorBranches
open PartnerTetherForks PartnerHalogenSpheres PartnerProjectedPaths PartnerLocalPrefix
open private source children cut comparisonRoot? from TetraStereo.Engine.RingAlkeneAuxiliary
open private child realStep from TetraStereo.Engine.RingEndocyclicCoreCut
open private Valid layout valid_root projected_sources keep from PartnerProjectedPaths
open private projected_member from PartnerComponentTotal
open private bound from PartnerRingTopology
open private baseAtoms carbon from PartnerDepth
open private local_link total_after_expansion copies from PartnerDonorBranches
open private weighted copies_agree duplicate from PartnerTetherForks
open private used_formula coreDegree Block.counts from PartnerHydrogenInventory
open private singleton stack from TetraStereo.Engine.RingRationalLigand
open private split_step from PartnerCutSpheres

private def edge := RingCoreCopies.joins [(0,1)]
private def policy (s : Bool) := fun a b => s && edge a b
private abbrev projected (s : Bool) := RingCoreCopies.project edge (policy s)
private abbrev root := canonicalCenterRoot 0

private theorem base_carbon (n : Nat) (once high : Bool) {i : Nat} (hi : i < alkeneArm n) :
    (molecularGraph n once high).atomZAt i = 6 := by
  let raw := skeleton n once high
  have len : (baseAtoms n once).length = alkeneArm n := by cases once <;> simp [baseAtoms,alkeneArm]
  obtain ⟨a,look⟩ := listGet?_exists_of_lt (baseAtoms n once) i (len ▸ hi)
  have spec : raw.atomAt? i = some a := by
    simpa only [raw,skeleton,atomAt?,listGet?_eq_getElem?,List.append_assoc,
      List.getElem?_append_left (len ▸ hi)] using look
  have elem : a.element = .C := by
    rw [listGet?_eq_getElem?] at look
    cases once <;> simp only [baseAtoms,Bool.false_eq_true,if_false,if_true,List.getElem?_set] at look
    all_goals (try split_ifs at look) <;> simp_all [carbon,AtomSpec.aliphatic,alkeneArm]
    all_goals subst a; rfl
  have after := raw.withExplicitHydrogens_atomAt?_of_lt _ _ spec
  change raw.withExplicitHydrogens.atomZAt i = 6
  simp [atomZAt,after,materializedAtomSpec,elem,Element.atomicNumber]

private def targetBonds (n : Nat) : List (Nat × ParsedBondKind) :=
  [(1,.double),(start n false,.single),(start n true,.single)]

private theorem root_inventory (n : Nat) (once high : Bool) :
    (inventory (molecularGraph n once high) 0).Perm ((targetBonds n).map fun (a,k) => (a,k.order)) := by
  let raw := skeleton n once high
  have inside : 0 < raw.atomCount := by rw [show raw.atomCount = _ from (heavy_counts n once high).1]; omega
  have rd := congrArg (fun xs : List Nat => xs[0]?) (all_counts n once high)
  have noH : raw.hydrogenCountAt 0 = 0 := by
    simpa [raw,inside,blocks,Block.counts,List.replicate_succ] using rd
  apply exhaust
  · simp [targetBonds,start,ParsedBondKind.order]
  · intro e mem
    obtain ⟨⟨a,k⟩,hit,rfl⟩ := List.mem_map.mp mem
    have old : a < raw.atomCount := by
      rw [show raw.atomCount = _ from (heavy_counts n once high).1]
      simp [targetBonds,start] at hit; omega
    have joined := ((fork_inventory n once high a k).1).mpr (by
      simp [targetBonds,start] at hit
      tauto)
    rcases (expanded_heavy_joined raw 0 a k inside old).mpr joined with he|he <;>
      exact local_link he (by simp [RawBond.connects])
  · change _ = raw.withExplicitHydrogens.incidentBondOrderSum 0
    rw [total_after_expansion _ _ inside,noH,used_formula]
    simp [targetBonds,ParsedBondKind.order,writtenValence,coreDegree]

private def rootNodes (n : Nat) :=
  [realStep root 1,duplicate root 1,realStep root (start n false),realStep root (start n true)]

private theorem root_children (n : Nat) (once high : Bool) :
    ((molecularGraph n once high).canonicalChildren root).Perm (rootNodes n) := by
  let m := molecularGraph n once high
  let row := (targetBonds n).map fun (a,k) => (a,k.order)
  have inv : (inventory m root.atom).Perm row := root_inventory n once high
  have nodes := children_from_inventory m root row rfl inv
  have ord : ∀ e ∈ row, m.canonicalBondOrder root e.1 = e.2 := by
    rintro ⟨a,k⟩ h
    change m.bondOrder 0 a = k
    apply local_order _ _ _ _ _ (inv.mem_iff.mpr h)
    · intro w hw
      have mem := inv.mem_iff.mp hw
      simp [row,targetBonds,start,ParsedBondKind.order] at h mem; grind
    · change 0 ≠ a
      simp [row,targetBonds,start] at h; omega
  rw [copies_agree _ _ _ ord] at nodes
  exact nodes

private def Carbon (n : Nat) (p : CanonicalBranchNode) : Prop :=
  p.atom < alkeneArm n ∧ ∀ d, p.provenance ≠ .phantom d

private theorem carbon_label (n : Nat) (once high : Bool) (p : CanonicalBranchNode)
    (good : Carbon n p) :
    (molecularGraph n once high).canonicalRule1aLabelAuthoritative? p = some ⟨6,1⟩ := by
  have six := base_carbon n once high good.1
  cases tag : p.provenance with
  | phantom d => exact False.elim (good.2 d tag)
  | multipleBondDuplicate d => rw [PartnerForkLabels.multiple_label n once high p d tag,six]
  | _ => simp [canonicalRule1aLabelAuthoritative?,tag,six]

private def forkTable (suppressed : Bool) : Table :=
  stack 6 (List.replicate (if suppressed then 2 else 3) ([[([],6)]] : Table))

private theorem uniform_children {α β : Type} (xs : List α) (f : α → Option β) (v : β)
    (all : ∀ x ∈ xs, f x = some v) : xs.mapM f = some (List.replicate xs.length v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons,all x (by simp),ih (fun a ha => all a (by simp [ha])),List.replicate_succ]

private theorem local_table (n : Nat) (once high s : Bool) (t : CanonicalSourceTree)
    (small : Carbon n (source t)) (kids : ∀ u ∈ children t, Carbon n (source u))
    (count : (children t).length = if s then 2 else 3) :
    observe? (molecularGraph n once high) 2 t = some (forkTable s) := by
  let m := molecularGraph n once high
  have rows := uniform_children (children t) (observe? m 1) ([[([],6)]] : Table) (by
    intro u hu
    simp [m,observe?,carbon_label _ _ _ _ (kids u hu),canonicalLabelValue,CIPAtomicLabel.effectiveDenominator]
    rfl)
  rw [observe?]
  simp [forkTable,carbon_label _ _ _ _ small,canonicalLabelValue,CIPAtomicLabel.effectiveDenominator,m] at rows ⊢
  rw [rows,count]
  rfl

private theorem root_cut_table (n : Nat) (once high s : Bool) {t u}
    (built : comparisonRoot? (molecularGraph n once high) 0 = some t) (mem : u ∈ children (projected s t)) :
    observe? (molecularGraph n once high) 2 (cut (projected s t) u none) = some (forkTable s) := by
  obtain ⟨p,cs⟩ := t
  obtain ⟨same,valid⟩ := valid_root (PartnerRootTotal.admitted n once high).1 (bound ..) built
  change p = root at same
  subst p
  have old := (layout valid).1.trans (root_children n once high)
  let view := projected s (.node root cs)
  have arr : ((children view).map source).Perm ((rootNodes n).filter (keep edge (policy s) root)) := by
    change ((RingCoreCopies.projectForest edge (policy s) root cs).toList.map source).Perm _
    rw [projected_sources]
    exact old.filter _
  apply local_table
  · change Carbon n root
    simp [Carbon,root,canonicalCenterRoot,alkeneArm]
  · intro v hv
    change v ∈ children (cut view u none) at hv
    have left : v ∈ (children view).erase u := by simpa [cut,children] using hv
    have orig := List.mem_of_mem_erase left
    have node := (List.mem_filter.mp (arr.mem_iff.mp (List.mem_map.mpr ⟨v,orig,rfl⟩))).1
    simp only [rootNodes,List.mem_cons,List.not_mem_nil,or_false] at node
    rcases node with eq|eq|eq|eq <;> rw [eq] <;>
      simp [Carbon,realStep,duplicate,alkeneArm,start] <;> omega
  · have size := arr.length_eq
    change u ∈ children view at mem
    change (children (cut view u none)).length = _
    simp only [cut,children,CanonicalSourceForest.toList_ofList,Option.toList_none,List.nil_append]
    change ((children view).erase u).length = _
    rw [List.length_erase_of_mem mem]
    simp only [List.length_map] at size
    rw [size]
    cases s <;> rfl

private def Fixed (m : RawMolecule) (s : Bool) (t : CanonicalSourceTree) :=
  Valid m t ∨ ∃ old, Valid m old ∧ t = projected s old

private theorem fixed_child {m s t} (ok : Fixed m s t) {u} (mem : u ∈ children t) : Fixed m s u := by
  rcases ok with ok|⟨⟨p,cs⟩,valid,rfl⟩
  · exact Or.inl ((layout ok).2 _ mem)
  · obtain ⟨v,hv,eq|eq⟩ := projected_member edge (policy s) p cs u mem
    · exact Or.inl (eq ▸ (layout valid).2 v hv)
    · exact Or.inr ⟨v,(layout valid).2 v hv,eq⟩

private theorem fixed_walk {m s c d} (xs : List Nat) (ok : Fixed m s c.tree)
    (walk : RingTwoSidedDonors.follow? xs c = some d) : Fixed m s d.tree := by
  induction xs generalizing c with
  | nil => cases walk; exact ok
  | cons a xs ih =>
    obtain ⟨u,hu,_,rest⟩ := split_step walk
    exact ih (c := c.enter u) (fixed_child ok hu) rest

private theorem remote_table (n : Nat) (once high s right : Bool) {t}
    (ok : Fixed (molecularGraph n once high) s t) (src : source t = nearNode n right) :
    observe? (molecularGraph n once high) 2 t = some (forkTable once) := by
  have inv := fork_children n once high right false
  have arr : ((children t).map source).Perm (forkChildren n once right false) := by
    rcases ok with orig|⟨⟨p,cs⟩,valid,rfl⟩
    · exact (layout orig).1.trans (src ▸ inv)
    · change p = nearNode n right at src
      subst p
      change ((RingCoreCopies.projectForest edge (policy s) (nearNode n right) cs).toList.map source).Perm _
      rw [projected_sources]
      have orig := ((layout valid).1.trans inv).filter (keep edge (policy s) (nearNode n right))
      convert orig using 1
      cases once <;> rfl
  apply local_table
  · rw [src]; simp [Carbon,nearNode,alkeneArm]; omega
  · intro u hu
    have node := arr.mem_iff.mp (List.mem_map.mpr ⟨u,hu,rfl⟩)
    cases once <;> simp only [forkChildren,Bool.false_eq_true,if_false,if_true,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at node
    · rcases node with eq|eq|eq <;> rw [eq] <;>
        simp [Carbon,duplicate,realStep,alkeneArm,side] <;> omega
    · rcases node with eq|eq <;> rw [eq] <;> simp [Carbon,realStep,alkeneArm,side] <;> omega
  · have size := arr.length_eq
    simpa only [List.length_map] using size.trans (by cases once <;> rfl)

/-- A particular subtree at a specified edge distance in a directed component. -/
inductive SubtreeAt : CanonicalSourceTree → Nat → CanonicalSourceTree → Prop where
  | here (t) : SubtreeAt t 0 t
  | down {t u d v} (member : u ∈ children t) (below : SubtreeAt u d v) : SubtreeAt t (d+1) v

private theorem walk_subtree {c dst} (steps : List Nat) (walk : RingTwoSidedDonors.follow? steps c = some dst) :
    SubtreeAt c.tree steps.length dst.tree := by
  induction steps generalizing c with
  | nil => cases walk; exact .here _
  | cons a xs ih =>
    obtain ⟨u,mem,_,rest⟩ := split_step walk
    exact .down mem (ih rest)

private theorem carry_subtree {c dst} (steps : List Nat) (walk : RingTwoSidedDonors.follow? steps c = some dst)
    {b d t} (prev : c.back = some b) (mark : SubtreeAt b d t) :
    ∃ back, dst.back = some back ∧ SubtreeAt back (d+steps.length) t := by
  induction steps generalizing c b d with
  | nil => cases walk; exact ⟨_,prev,mark⟩
  | cons a steps ih =>
    obtain ⟨u,_,_,rest⟩ := split_step walk
    have mem : b ∈ children (cut c.tree u c.back) := by simp [cut,children,prev]
    obtain ⟨back,hit,deep⟩ := ih rest rfl (.down mem mark)
    exact ⟨back,hit,by simpa only [List.length_cons,show d+1+steps.length = d+(steps.length+1) by omega] using deep⟩

open private follow_append from TetraStereo.Engine.RingRawForkExchange
open private donorPath from PartnerHalogenSpheres

/-- At distance n+4 inside each actual donor component, the two forks have identical
carbon roots. Their next rows consist of two or three carbons according to the
target copy policy and the remote bond order, respectively. -/
theorem fork_pair (n : Nat) (once high s right : Bool) :
    let m := molecularGraph n once high
    ∃ (t : CanonicalSourceTree) (c : Cursor) (back out a b : CanonicalSourceTree), comparisonRoot? m 0 = some t ∧
      RingTwoSidedDonors.follow? (donorPath n right) ⟨projected s t,none⟩ = some c ∧ c.back = some back ∧
      (source back).atom = incoming n right ∧ out ∈ children c.tree ∧ (source out).atom = tether n ∧
      SubtreeAt back (n+4) a ∧ SubtreeAt out (n+4) b ∧
      source a = root ∧ source b = nearNode n right ∧
      observe? m 2 a = some (forkTable s) ∧ observe? m 2 b = some (forkTable once) ∧
      PartnerDecidingSphere.firstDecision? m 2 a b =
        (if s == once then none else some (2,if once then Ordering.gt else .lt)) := by
  intro m
  have inside := bound n once high
  have admit := PartnerRootTotal.admitted n once high
  obtain ⟨t,built⟩ := PartnerRootTotal.comparison_root n once high 0 inside
  let c0 : Cursor := ⟨projected s t,none⟩
  obtain ⟨c,run,_,_,parent⟩ := projected_walk admit inside built edge (policy s) _ (donor_children n once high right).1
  change RingTwoSidedDonors.follow? (donorPath n right) c0 = some c at run
  obtain ⟨par,prev,idPar,_⟩ := parent (by simp)
  let tail := List.range' (start n right+1) (n+3) ++ [2]
  have steps : donorPath n right = start n right :: tail := rfl
  obtain ⟨u,mem,_,rest⟩ := split_step (steps ▸ run)
  let a := cut c0.tree u none
  obtain ⟨back,hit,depthA⟩ := carry_subtree tail rest (b := a) rfl (.here a)
  have readA := root_cut_table n once high s built mem
  obtain ⟨dst,toDst,sourceB,_,_⟩ := projected_walk admit inside built edge (policy s) _ (both_arrivals n once high right).1
  have split : itinerary n right = donorPath n right ++ (span n ++ [3]) := by simp [itinerary,donorPath,List.append_assoc]
  change RingTwoSidedDonors.follow? (itinerary n right) c0 = some dst at toDst
  have fixed : Fixed m s c0.tree := Or.inr ⟨t,(valid_root admit.1 inside built).2,rfl⟩
  have readB := remote_table n once high s right (fixed_walk _ fixed toDst) sourceB
  rw [split,follow_append,run] at toDst
  let restPath := List.range' (tether n+1) (n+3) ++ [3]
  have head : span n ++ [3] = tether n :: restPath := rfl
  obtain ⟨out,om,oid,last⟩ := split_step (a := tether n) (by simpa only [head,Option.bind_some] using toDst)
  have rootId : source a = root := by
    have h := (valid_root admit.1 inside built).1
    cases t; exact h
  refine ⟨t,c,back,out,a,dst.tree,built,run,hit,(Option.some.inj (hit.symm.trans prev)) ▸ idPar,om,oid,
    ?_,?_,rootId,sourceB,readA,readB,?_⟩
  · simpa [tail] using depthA
  · simpa [restPath] using walk_subtree restPath last
  · rw [PartnerDecidingSphere.firstDecision?,readA,readB]
    cases s <;> cases once <;> decide

end PartnerCopyForks
assert_kernel_only PartnerCopyForks.fork_pair
