import TetraStereo.Engine.RingOccurrenceReachability

/-! Recover the real occurrence represented by a child of a reached real atom,
including the positive copies of a multiple bond. -/
namespace TetraStereo.Engine.RingMultipleBondOrigins
open OneCenter RawMolecule RingAuxiliaryClosureChoice RingRawForkExchange RingDonorCentroid
open Rule1bRepresentedAtomObservation
open private RingAlkeneAuxiliary.source from TetraStereo.Engine.RingAlkeneAuxiliary
open private tree_root child_tree followed walk_data follow_append from TetraStereo.Engine.RingRawForkExchange
open private single_step from TetraStereo.Engine.RingOccurrenceReachability
open private RawMolecule.canonicalChildren_atom_real_count RawMolecule.canonicalChildren_atom_count
  from TetraStereo.OneCenter.ProductionCIPMultiplicity

private theorem walk_parent (p : CanonicalBranchNode) (xs : List Nat)
    (head : p.atom ∈ p.history) (parent : p.parent ∈ p.history) :
    (walk p xs).parent ∈ (walk p xs).history := by
  induction xs generalizing p with
  | nil => exact parent
  | cons a xs ih =>
    exact ih (⟨a,p.atom,a::p.history,.realAtom⟩ : CanonicalBranchNode) (by simp) (by simp [head])

private theorem fresh_sibling {m : RawMolecule} (admit : m.Admissible) {p n : CanonicalBranchNode}
    (live : p.provenance = .realAtom) (head : p.history.head? = some p.atom)
    (parent : p.parent ∈ p.history) (child : n ∈ m.canonicalChildren p) (fresh : n.atom ∉ p.history) :
    ∃ q ∈ m.canonicalChildren p, q.atom = n.atom ∧ q.provenance = .realAtom := by
  have self : p.atom ≠ n.atom := fun eq => fresh (eq ▸ List.mem_of_mem_head? head)
  have away : n.atom ≠ p.parent := fun eq => fresh (eq ▸ parent)
  have any : 0 < (m.canonicalChildren p).countP (fun q => q.atom == n.atom) :=
    List.countP_pos_iff.mpr ⟨n,child,by simp⟩
  rw [RawMolecule.canonicalChildren_atom_count m p n.atom live admit.1 admit.2 head] at any
  have pos : 0 < m.canonicalBondOrder p n.atom := by omega
  have one := RawMolecule.canonicalChildren_atom_real_count m p n.atom live admit.1 admit.2 head
  simp [self,pos,away,fresh] at one
  obtain ⟨q,member,ok⟩ := List.countP_pos_iff.mp (one.symm ▸ Nat.zero_lt_one)
  cases h : q.provenance <;> simp [h] at ok
  exact ⟨q,member,ok,h⟩

private theorem fresh_step {m : RawMolecule} (admit : m.Admissible) {gen p} {c : Cursor}
    (tree : RingCoreCopies.occurrenceTree? m gen p = some c.tree) (live : p.provenance = .realAtom)
    (head : p.history.head? = some p.atom) {q} (child : q ∈ m.canonicalChildren p)
    (real : q.provenance = .realAtom) :
    ∃ next, RingTwoSidedDonors.follow? [q.atom] c = some next ∧ RingAlkeneAuxiliary.source next.tree = q := by
  cases gen with
  | zero =>
    unfold RingCoreCopies.occurrenceTree? at tree
    split at tree <;> try contradiction
    rename_i terminal
    simp [canonicalTerminal,CanonicalBranchNode.forcedLeaf,live] at terminal
    simp [terminal] at child
  | succ k =>
    obtain ⟨u,member,built⟩ := child_tree tree child
    have eq := tree_root built
    exact ⟨c.enter u,by simpa only [eq] using single_step admit.1 admit.2 tree live head member (eq ▸ real),eq⟩

/-- For every generated child of a reached atom the first occurrence of its
endpoint along its extended history addresses a real node in the same tree.
Fresh copies select their sibling. Returning copies select a prefix ancestor. -/
theorem represented_origin_total {m : RawMolecule} (admit : m.Admissible) {gen root view path c n}
    (tree : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    (reached : RingTwoSidedDonors.follow? path ⟨view,none⟩ = some c)
    (child : n ∈ m.canonicalChildren (RingAlkeneAuxiliary.source c.tree)) :
    ∃ o, bondOrigin? view n = some o := by
  let p := walk (canonicalCenterRoot root) path
  have sub := (followed path gen _ _ _ tree reached).2
  have atParent : RingAlkeneAuxiliary.source c.tree = p := tree_root sub
  rw [atParent] at child
  obtain ⟨trace,head,live⟩ := walk_data (canonicalCenterRoot root) path rfl rfl
  change p.history.reverse = root :: path at trace
  have hist := m.canonicalChildren_history p n child
  by_cases old : n.atom ∈ p.history
  · obtain ⟨i,found,_⟩ := canonicalHistoryDistance_eq_index_of_mem p n.atom old
    have first := firstNatIndex?_append_eq_left_of_found n.atom p.history.reverse [n.atom] ⟨i,found⟩
    have selected := RawMolecule.firstNatIndex?_eq_some_imp_getElem? _ _ _ found
    have bound := firstNatIndex?_eq_some_imp_lt_length _ _ _ found
    have prefixEq : (p.history.reverse ++ [n.atom]).take (i+1) = p.history.reverse.take (i+1) := by
      rw [List.take_append]
      rw [Nat.sub_eq_zero_of_le (by omega : i+1 ≤ p.history.reverse.length)]
      simp
    have address : bondAddress? n = some (root :: path.take i) := by
      simp only [bondAddress?,canonicalRepresentedSphere?,hist,List.reverse_cons,first,found]
      change some ((p.history.reverse ++ [n.atom]).take (i+1)) = _
      rw [prefixEq,trace]
      rfl
    have pre := reached
    rw [← List.take_append_drop i path,follow_append] at pre
    obtain ⟨cursor,part,_⟩ := Option.bind_eq_some_iff.mp pre
    have atOrigin := tree_root (followed (path.take i) gen _ _ _ tree part).2
    obtain ⟨originTrace,originHead,originReal⟩ := walk_data (canonicalCenterRoot root) (path.take i) rfl rfl
    change (walk (canonicalCenterRoot root) (path.take i)).history.reverse = root :: path.take i at originTrace
    have last : (p.history.reverse.take (i+1)).getLast? = some n.atom := by simp [List.getLast?_take,selected]
    rw [trace] at last
    rw [← List.getLast?_reverse,originTrace] at originHead
    have same := Option.some.inj (originHead.symm.trans (by simpa using last))
    have rev := congrArg List.reverse originTrace
    simp only [List.reverse_reverse,List.reverse_cons] at rev
    exact ⟨walk (canonicalCenterRoot root) (path.take i),by simp [bondOrigin?,address,part,atOrigin,same,rev,originReal]⟩
  · have par := walk_parent (canonicalCenterRoot root) path (by simp [canonicalCenterRoot]) (by simp [canonicalCenterRoot])
    obtain ⟨q,member,atom,real⟩ := fresh_sibling admit live head par child old
    obtain ⟨next,step,eq⟩ := fresh_step admit sub live head member real
    rw [atom] at step
    have together : RingTwoSidedDonors.follow? (path ++ [n.atom]) ⟨view,none⟩ = some next := by
      simp [follow_append,reached,step]
    have first := firstNatIndex?_append_singleton_of_not_mem n.atom p.history.reverse (by simpa using old)
    have addr : bondAddress? n = some (root :: (path ++ [n.atom])) := by
      simp only [bondAddress?,canonicalRepresentedSphere?,hist,List.reverse_cons,first]
      change some ((p.history.reverse ++ [n.atom]).take (p.history.reverse.length+1)) = _
      rw [show p.history.reverse.length+1 = (p.history.reverse ++ [n.atom]).length by simp, List.take_length,trace]
      rfl
    have qhist := m.canonicalChildren_history p q member
    have rev := congrArg List.reverse trace
    simp only [List.reverse_reverse,List.reverse_cons] at rev
    exact ⟨q,by simp [bondOrigin?,addr,together,eq,atom,real,qhist,rev]⟩

end TetraStereo.Engine.RingMultipleBondOrigins

assert_kernel_only TetraStereo.Engine.RingMultipleBondOrigins.represented_origin_total
