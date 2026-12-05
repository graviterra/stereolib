import TetraStereo.Engine.RingRawForkExchange
import TetraStereo.OneCenter.ProductionCIPMultiplicity

/-! Atom-addressed navigation of a generated tree with unique physical bonds. -/
namespace TetraStereo.Engine.RingOccurrenceReachability
open OneCenter RawMolecule RingDonorCentroid RingRawForkExchange
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children from TetraStereo.Engine.RingAlkeneAuxiliary
open private tree_root unpack followed walk_data follow_append from TetraStereo.Engine.RingRawForkExchange
open private RawMolecule.canonicalChildren_atom_real_count from TetraStereo.OneCenter.ProductionCIPMultiplicity

private def realAt (a : Nat) (p : CanonicalBranchNode) := !p.forcedLeaf && p.atom == a

private theorem real_count {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    {p : CanonicalBranchNode} (real : p.provenance = .realAtom)
    (head : p.history.head? = some p.atom) (a : Nat) :
    (m.canonicalChildren p).countP (realAt a) ≤ 1 := by
  have eq := RawMolecule.canonicalChildren_atom_real_count m p a real well unique head
  apply le_trans (Nat.le_of_eq (Eq.trans ?_ eq))
  · split_ifs <;> decide
  · apply congrArg (fun f => (m.canonicalChildren p).countP f)
    funext q
    cases h : q.provenance <;> simp [realAt,CanonicalBranchNode.forcedLeaf,h]

private theorem sources {m gen p t} (tree : RingCoreCopies.occurrenceTree? m (gen+1) p = some t) :
    (RingAlkeneAuxiliary.children t).map RingAlkeneAuxiliary.source = m.canonicalChildren p := by
  obtain ⟨cs,all,eq⟩ := Option.bind_eq_some_iff.mp tree
  cases eq
  simp only [RingAlkeneAuxiliary.children,unpack]
  have paired := CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ all
  generalize m.canonicalChildren p = ns at paired ⊢
  clear tree all
  induction paired with
  | nil => rfl
  | cons h _ ih => simp [tree_root h,ih]

private theorem single_step {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    {gen p} {c : Cursor} (tree : RingCoreCopies.occurrenceTree? m (gen+1) p = some c.tree)
    (real : p.provenance = .realAtom) (head : p.history.head? = some p.atom)
    {u} (member : u ∈ RingAlkeneAuxiliary.children c.tree)
    (live : (RingAlkeneAuxiliary.source u).provenance = .realAtom) :
    RingTwoSidedDonors.follow? [(RingAlkeneAuxiliary.source u).atom] c = some (c.enter u) := by
  let a := (RingAlkeneAuxiliary.source u).atom
  let kids := (RingAlkeneAuxiliary.children c.tree).filter fun t => realAt a (RingAlkeneAuxiliary.source t)
  have mem : u ∈ kids := List.mem_filter.mpr ⟨member,by simp [a,realAt,CanonicalBranchNode.forcedLeaf,live]⟩
  have small := real_count well unique real head a
  rw [← sources tree,List.countP_map] at small
  have len : kids.length ≤ 1 := by simpa only [kids,← List.countP_eq_length_filter] using small
  have only : kids = [u] := by
    cases h : kids with
    | nil => simp [h] at mem
    | cons x xs =>
      cases xs with
      | nil => simpa [h] using (List.mem_singleton.mp (h ▸ mem)).symm
      | cons => simp [h] at len
  change (match kids with | [t] => RingTwoSidedDonors.follow? [] (c.enter t) | _ => none) = _
  rw [only]
  rfl

/-- A real cursor has its original history as an executable address. A ring
duplicate has a successful lookup in the original view. -/
private def Tracked (root : Nat) (view : CanonicalSourceTree) (c : Cursor) : Prop :=
  let n := RingAlkeneAuxiliary.source c.tree
  (n.provenance = .realAtom →
    RingTwoSidedDonors.follow? n.history.reverse.tail ⟨view,none⟩ = some c) ∧
  (∀ d, n.provenance = .ringDuplicate d →
    RingAuxiliaryClosureChoice.origin? view n d =
      some (walk (canonicalCenterRoot root) (n.history.tail.reverse.tail.take d)))

private theorem track_reach {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    {fuel root view} (whole : RingCoreCopies.occurrenceTree? m fuel (canonicalCenterRoot root) = some view)
    {c dst : Cursor} (reach : Reach c dst) {gen p}
    (tree : RingCoreCopies.occurrenceTree? m gen p = some c.tree)
    (head : p.history.head? = some p.atom) (start : Tracked root view c) : Tracked root view dst := by
  induction reach generalizing gen p with
  | here => exact start
  | @step u c dst member _ ih =>
    cases gen with
    | zero =>
      unfold RingCoreCopies.occurrenceTree? at tree
      split at tree <;> try contradiction
      have eq := Option.some.inj tree
      simp [← eq,RingAlkeneAuxiliary.children,CanonicalSourceForest.toList] at member
    | succ gen =>
      have src := tree_root tree
      have child : RingAlkeneAuxiliary.source u ∈ m.canonicalChildren p := by
        rw [← sources tree]; exact List.mem_map_of_mem member
      obtain ⟨cs,built,eq⟩ := Option.bind_eq_some_iff.mp tree
      have member' := member
      rw [← Option.some.inj eq] at member'
      simp only [RingAlkeneAuxiliary.children,unpack] at member'
      obtain ⟨q,hq,sub⟩ := RingRetainedUnitPass.forOutput built member'
      have rootEq := tree_root sub
      rw [← rootEq] at sub
      have hist := m.canonicalChildren_history p _ child
      have live : p.provenance = .realAtom := by
        cases h : p.provenance <;> simp_all [canonicalChildren,CanonicalBranchNode.forcedLeaf]
      have addr := start.1 (src ▸ live)
      rw [src] at addr
      apply ih sub (by simp [hist])
      constructor
      · intro ureal
        change (RingAlkeneAuxiliary.source u).provenance = .realAtom at ureal
        change RingTwoSidedDonors.follow? (RingAlkeneAuxiliary.source u).history.reverse.tail _ = _
        have nonempty : p.history.reverse ≠ [] := by
          intro empty
          simp at empty
          simp [empty] at head
        rw [hist,List.reverse_cons,List.tail_append_of_ne_nil nonempty,follow_append,addr]
        exact single_step well unique tree live head member ureal
      · intro d tag
        change RingAuxiliaryClosureChoice.origin? view (RingAlkeneAuxiliary.source u) d = _
        have found := reached_closure_origin whole addr (src ▸ child) tag
        simpa only [Cursor.enter,hist,List.tail_cons] using found

private theorem root_tracked {m gen root view} (tree : RingCoreCopies.occurrenceTree? m gen
    (canonicalCenterRoot root) = some view) : Tracked root view ⟨view,none⟩ := by
  simp [Tracked,tree_root tree,canonicalCenterRoot,RingTwoSidedDonors.follow?]

/-- Every real occurrence in the generated tree can be recovered by its recorded
atom address, including its incoming component. -/
theorem real_occurrence_located {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    {gen root view} (tree : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    {c : Cursor} (occurs : Reach ⟨view,none⟩ c) (real : (RingAlkeneAuxiliary.source c.tree).provenance = .realAtom) :
    RingTwoSidedDonors.follow? (RingAlkeneAuxiliary.source c.tree).history.reverse.tail ⟨view,none⟩ = some c :=
  (track_reach well unique tree occurs tree rfl (root_tracked tree)).1 real

/-- At every ring-duplicate occurrence, the actual guarded lookup returns the
real ancestor at its stored construction position on the path to its parent. -/
theorem every_closure_origin {m : RawMolecule} (well : m.WellFormed) (unique : m.BondRecordsUnique)
    {gen root view} (tree : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    {c : Cursor} (occurs : Reach ⟨view,none⟩ c) {d}
    (tag : (RingAlkeneAuxiliary.source c.tree).provenance = .ringDuplicate d) :
    let n := RingAlkeneAuxiliary.source c.tree
    RingAuxiliaryClosureChoice.origin? view n d =
      some (walk (canonicalCenterRoot root) (n.history.tail.reverse.tail.take d)) :=
  (track_reach well unique tree occurs tree rfl (root_tracked tree)).2 d tag

end TetraStereo.Engine.RingOccurrenceReachability

assert_kernel_only TetraStereo.Engine.RingOccurrenceReachability.real_occurrence_located
assert_kernel_only TetraStereo.Engine.RingOccurrenceReachability.every_closure_origin
