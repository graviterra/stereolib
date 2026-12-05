import TetraStereo.Engine.RingSaturatedComponentTotal
import TetraStereo.OneCenter.CIPAuthoritativeValenceBondingNumber
import TetraStereo.OneCenter.CertifiedOwnerContextRule3Source

/-! Recover the real/duplicate bit at any node of an oriented single-bond
component from its element and the presence of children. -/
namespace TetraStereo.Engine.RingValenceLeaves
open OneCenter RawMolecule RingDonorCentroid
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children RingAlkeneAuxiliary.cut
  from TetraStereo.Engine.RingAlkeneAuxiliary
open private RingDonorCentroid.children from TetraStereo.Engine.RingDonorCentroid
open private sources from TetraStereo.Engine.RingOccurrenceReachability
open private tree_root unpack from TetraStereo.Engine.RingRawForkExchange
open private single_child from TetraStereo.Engine.RingSaturatedComponentTotal
open private RawMolecule.canonicalChildren_atom_count from TetraStereo.OneCenter.ProductionCIPMultiplicity

/-- Two distinct physical neighbors, counted on the written graph. -/
def TwoNeighbors (m : RawMolecule) (a : Nat) : Prop :=
  ∃ x y, x ≠ y ∧ 0 < m.bondOrder a x ∧ 0 < m.bondOrder a y

/-- The atomic number distinguishes atoms with at least two neighbors from
atoms with at most one. For an explicitly hydrogenated hydrocarbon choose
`many z := (z == 6)`. No bound on the number or arrangement of rings occurs. -/
def Separated (m : RawMolecule) (many : Nat → Bool) : Prop :=
  ∀ a, a < m.atomCount → (many (m.atomZAt a) = true ↔ TwoNeighbors m a)

private theorem unit_order {m : RawMolecule} (single : ∀ b ∈ m.bonds, b.kind = .single)
    (p : CanonicalBranchNode) (a : Nat) : m.canonicalBondOrder p a ≤ 1 := by
  have raw : m.bondOrder p.atom a ≤ 1 := by
    have directed (u v : Nat) : m.directedBondOrder u v ≤ 1 :=
      TetraStereo.UniversalProof.NativeChronologicalChildMultiplicity.single_raw_fold_le_one _ single u v 0 (by decide)
    unfold bondOrder
    split <;> first | exact Nat.zero_le _ | exact max_le (directed _ _) (directed _ _)
  unfold canonicalBondOrder
  split <;> (try split_ifs) <;> first | exact Nat.le_refl 1 | exact raw

private theorem emitted_iff {m : RawMolecule} (admit : m.Admissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {p : CanonicalBranchNode}
    (real : p.provenance = .realAtom) (head : p.history.head? = some p.atom) (a : Nat) :
    (∃ q ∈ m.canonicalChildren p, q.atom = a) ↔ 0 < m.bondOrder p.atom a ∧ a ≠ p.parent := by
  have count := RawMolecule.canonicalChildren_atom_count m p a real admit.1 admit.2 head
  have pos : 0 < m.canonicalBondOrder p a ↔ 0 < m.bondOrder p.atom a :=
    ⟨m.canonicalBondOrder_pos_imp_bondOrder_pos p a head,
      AuthoritativeCIPValenceBondingNumber.canonicalBondOrder_pos_of_bondOrder_pos m p a⟩
  have bound := unit_order single p a
  have eq : (∃ q ∈ m.canonicalChildren p, q.atom = a) ↔
      0 < (m.canonicalChildren p).countP (fun q => q.atom == a) := by simp
  rw [eq,count,← pos]
  split_ifs <;> simp_all

/-- A previously visited atom with at most one neighbor already has that
neighbor on the path. If it is the current atom, the old atom is its parent. -/
private def UsedEnds (m : RawMolecule) (p : CanonicalBranchNode) : Prop :=
  ∀ a ∈ p.history, a ≠ p.atom → ¬TwoNeighbors m a →
    ∀ b, 0 < m.bondOrder a b → b ∈ p.history ∧ (b = p.atom → a = p.parent)

private theorem extend_ends {m p q} (used : UsedEnds m p)
    (child : q ∈ m.canonicalChildren p) (fresh : q.atom ∉ p.history)
    (edge : 0 < m.bondOrder p.atom q.atom) : UsedEnds m q := by
  intro a mem away tip b adj
  have old : a ∈ p.history := (List.mem_cons.mp ((m.canonicalChildren_history p q child) ▸ mem)).resolve_left away
  rw [m.canonicalChildren_history p q child,m.canonicalChildren_parent_eq p q child]
  by_cases atParent : a = p.atom
  · subst a
    have eq : b = q.atom := by
      by_contra diff
      exact tip ⟨b,q.atom,diff,adj,edge⟩
    exact ⟨by simp [eq],fun _ => rfl⟩
  · obtain ⟨seen,_⟩ := used a old atParent tip b adj
    exact ⟨List.mem_cons_of_mem _ seen, fun h => False.elim (fresh (h ▸ seen))⟩

private theorem closure_two {m : RawMolecule} (admit : m.Admissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {p q} (used : UsedEnds m p)
    (real : p.provenance = .realAtom) (head : p.history.head? = some p.atom)
    (child : q ∈ m.canonicalChildren p) {d} (tag : q.provenance = .ringDuplicate d) :
    TwoNeighbors m q.atom := by
  obtain ⟨seen,_,away⟩ := m.canonicalChildren_ringDuplicate_data p q head child d tag
  obtain ⟨edge,forward⟩ := (emitted_iff admit single real head q.atom).mp ⟨q,child,rfl⟩
  by_contra tip
  rw [m.bondOrder_symm] at edge
  exact forward ((used q.atom seen away tip p.atom edge).2 rfl)

private theorem all_sources {m gen p t} (tree : RingCoreCopies.occurrenceTree? m gen p = some t) :
    (RingAlkeneAuxiliary.children t).map RingAlkeneAuxiliary.source = m.canonicalChildren p := by
  cases gen with
  | succ => exact sources tree
  | zero =>
    unfold RingCoreCopies.occurrenceTree? at tree
    split at tree <;> try contradiction
    rename_i leaf
    cases tree
    cases h : p.forcedLeaf <;> simp_all [canonicalTerminal,canonicalChildren,
      RingAlkeneAuxiliary.children,CanonicalSourceForest.toList]

/-- In a ligand component the incoming edge is already removed. The
remaining children and the atomic number determine the duplicate bit. -/
inductive Decodes (m : RawMolecule) (many : Nat → Bool) : CanonicalSourceTree → Prop where
  | node {t}
      (kind : (RingAlkeneAuxiliary.source t).provenance = .realAtom ∨
        ∃ d, (RingAlkeneAuxiliary.source t).provenance = .ringDuplicate d)
      (mark : (RingAlkeneAuxiliary.source t).forcedLeaf =
        (many (m.atomZAt (RingAlkeneAuxiliary.source t).atom) && (RingAlkeneAuxiliary.children t).isEmpty))
      (children : ∀ u ∈ RingAlkeneAuxiliary.children t, Decodes m many u) : Decodes m many t

private def Centered (m : RawMolecule) (many : Nat → Bool) (c : Cursor) : Prop :=
  ((RingAlkeneAuxiliary.source c.tree).provenance = .realAtom ∨ ∃ d, (RingAlkeneAuxiliary.source c.tree).provenance = .ringDuplicate d) ∧
  (RingAlkeneAuxiliary.source c.tree).forcedLeaf =
    (many (m.atomZAt (RingAlkeneAuxiliary.source c.tree).atom) && (c.sides.length == 1)) ∧
  ∀ u ∈ c.sides, Decodes m many u

private theorem empty_length {α : Type} (xs : List α) : xs.isEmpty = (xs.length == 0) := by
  cases xs <;> simp

private theorem move {m many} {c : Cursor} (ok : Centered m many c)
    {u} (member : u ∈ RingAlkeneAuxiliary.children c.tree) : Centered m many (c.enter u) := by
  have present : u ∈ c.sides := List.mem_append_right _ member
  obtain ⟨kind,mark,kids⟩ := ok.2.2 u present
  refine ⟨kind,?_,?_⟩
  · simpa [Cursor.sides,Cursor.enter,empty_length] using mark
  · intro v hv
    change v ∈ [_] ++ RingAlkeneAuxiliary.children u at hv
    rcases List.mem_append.mp hv with prev | next
    · have same := List.mem_singleton.mp prev
      subst v
      constructor
      · exact ok.1
      · have len := List.length_erase_of_mem member
        have eq : (c.sides.length == 1) = (c.back.toList ++ (RingAlkeneAuxiliary.children c.tree).erase u).isEmpty := by
          have pos := List.length_pos_of_mem member
          apply Bool.eq_iff_iff.mpr
          simp only [empty_length,beq_iff_eq,Cursor.sides,List.length_append,RingDonorCentroid.children,len]
          omega
        simpa only [RingAlkeneAuxiliary.cut,RingAlkeneAuxiliary.children,RingAlkeneAuxiliary.source,unpack,eq] using ok.2.1
      · intro s hs
        simp only [RingAlkeneAuxiliary.cut,RingAlkeneAuxiliary.children,unpack] at hs
        rcases List.mem_append.mp hs with prev | sibling
        · exact ok.2.2 _ (List.mem_append_left _ prev)
        · exact ok.2.2 _ (List.mem_append_right _ (List.mem_of_mem_erase sibling))
    · exact kids _ next

private theorem generated_marks {m : RawMolecule} (admit : m.Admissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {many} (separated : Separated m many)
    {gen p t} (tree : RingCoreCopies.occurrenceTree? m gen p = some t)
    (head : p.history.head? = some p.atom) (valid : p.atom < m.atomCount)
    (ends : p.provenance = .realAtom → UsedEnds m p)
    (kind : p.provenance = .realAtom ∨ (p.forcedLeaf = true ∧ TwoNeighbors m p.atom))
    (atRoot : Bool) (root : atRoot = true → p.provenance = .realAtom ∧ p.parent = p.atom) :
    p.forcedLeaf = (many (m.atomZAt p.atom) &&
      ((RingAlkeneAuxiliary.children t).length + (if atRoot then 0 else 1) == 1)) ∧
    ∀ u ∈ RingAlkeneAuxiliary.children t, Decodes m many u := by
  induction gen generalizing p t atRoot with
  | _ =>
    have src := all_sources tree
    constructor
    · rcases kind with real | ⟨leaf,multiple⟩
      · have plain : p.forcedLeaf = false := by simp [CanonicalBranchNode.forcedLeaf,real]
        rw [plain]
        cases hm : many (m.atomZAt p.atom) with
        | false => rfl
        | true =>
          obtain ⟨x,y,ne,hx,hy⟩ := (separated _ valid).mp hm
          have has (a : Nat) (adj : 0 < m.bondOrder p.atom a) (away : a ≠ p.parent) :
              a ∈ (RingAlkeneAuxiliary.children t).map (fun u => (RingAlkeneAuxiliary.source u).atom) := by
            obtain ⟨q,hq,eq⟩ := (emitted_iff admit single real head a).mpr ⟨adj,away⟩
            rw [← src] at hq
            obtain ⟨u,hu,found⟩ := List.mem_map.mp hq
            exact List.mem_map.mpr ⟨u,hu,by rw [found,eq]⟩
          cases atRoot with
          | false =>
            have mem : ∃ a, a ∈ (RingAlkeneAuxiliary.children t).map (fun u => (RingAlkeneAuxiliary.source u).atom) := by
              by_cases h : x = p.parent
              · exact ⟨y,has y hy (by grind)⟩
              · exact ⟨x,has x hx h⟩
            obtain ⟨_,mem⟩ := mem
            have positive := List.length_pos_of_mem mem
            simp at positive
            simp [Nat.ne_of_gt positive]
          | true =>
            have away (a : Nat) (adj : 0 < m.bondOrder p.atom a) : a ≠ p.parent := by
              rw [(root rfl).2]
              rintro rfl
              simp [bondOrder] at adj
            have mx := has x hx (away _ hx)
            have my := has y hy (away _ hy)
            cases h : RingAlkeneAuxiliary.children t with
            | nil => simp
            | cons u us =>
              cases us with
              | nil => simp [h] at mx my; exact False.elim (ne (mx.trans my.symm))
              | cons => simp
      · have low : atRoot = false := by
          cases atRoot with
          | false => rfl
          | true => simp [CanonicalBranchNode.forcedLeaf,(root rfl).1] at leaf
        have empty : RingAlkeneAuxiliary.children t = [] := by
          have nil : m.canonicalChildren p = [] := by simp [canonicalChildren,leaf]
          simpa [nil] using src
        simp [leaf,(separated _ valid).mpr multiple,empty,low]
    · intro u member
      first
      | unfold RingCoreCopies.occurrenceTree? at tree
        split at tree <;> try contradiction
        rw [← Option.some.inj tree] at member
        simp [RingAlkeneAuxiliary.children,CanonicalSourceForest.toList] at member
      | obtain ⟨cs,built,eq⟩ := Option.bind_eq_some_iff.mp tree
        have hu := member
        rw [← Option.some.inj eq] at hu
        simp only [RingAlkeneAuxiliary.children,unpack] at hu
        obtain ⟨q,child,sub⟩ := RingRetainedUnitPass.forOutput built hu
        have real : p.provenance = .realAtom := by
          cases h : p.provenance <;> simp_all [canonicalChildren,CanonicalBranchNode.forcedLeaf]
        have data := LocalizedGenericMarkedRecalculation.mem_canonicalChildren m p q child
        have range := data.2.2 (fun b hb => ⟨(admit.1 b hb).1,(admit.1 b hb).2.1⟩)
        have edge := ((emitted_iff admit single real head q.atom).mp ⟨q,child,rfl⟩).1
        have qKind : q.provenance = .realAtom ∨ (q.forcedLeaf = true ∧ TwoNeighbors m q.atom) := by
          rcases single_child single child with live | ⟨d,tag⟩
          · exact Or.inl live
          · exact Or.inr ⟨by simp [CanonicalBranchNode.forcedLeaf,tag],
              closure_two admit single (ends real) real head child tag⟩
        rename_i remaining ih
        obtain ⟨mark,kids⟩ := ih sub (by simp [data.1]) range
          (fun live => extend_ends (ends real) child (data.2.1 (by simp [CanonicalBranchNode.forcedLeaf,live])) edge)
          qKind false (by simp)
        exact .node (by simpa [tree_root sub] using single_child single child) (by simpa [tree_root sub,empty_length] using mark) kids

/-- The whole incidence component can be decoded at every cursor, including
the incoming cut after any number of reorientations. -/
theorem every_incidence_decodes {m : RawMolecule} (admit : m.Admissible)
    (single : ∀ b ∈ m.bonds, b.kind = .single) {many} (separated : Separated m many)
    {gen root view} (tree : RingCoreCopies.occurrenceTree? m gen (canonicalCenterRoot root) = some view)
    (inRange : root < m.atomCount) {c : Cursor} (route : Reach ⟨view,none⟩ c) :
    ∀ u ∈ c.sides, Decodes m many u := by
  have marks := generated_marks admit single separated tree rfl inRange
    (by simp [UsedEnds,canonicalCenterRoot]) (Or.inl rfl) true (by simp [canonicalCenterRoot])
  have start : Centered m many ⟨view,none⟩ := by
    refine ⟨Or.inl (by rw [tree_root tree]; rfl),?_⟩
    simpa [Cursor.sides,tree_root tree] using marks
  suffices transport : ∀ {a b : Cursor}, Reach a b → Centered m many a → Centered m many b from
    (transport route start).2.2
  intro a b reach state
  induction reach with
  | here => exact state
  | step mem _ ih => exact ih (move state mem)

end TetraStereo.Engine.RingValenceLeaves
assert_kernel_only TetraStereo.Engine.RingValenceLeaves.every_incidence_decodes
