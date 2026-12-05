import TetraStereo.Engine.RingAlkeneUniformOrder
import TetraStereo.Engine.RingValenceRankTotal

/-! Recover copy status after ring closure and multiple-bond expansion.
All paths start at an actual atom of the molecule. -/
namespace TetraStereo.Engine.RingAlkeneValence
open OneCenter RawMolecule RingValenceLeaves RingAlkeneRefinement
open private UsedEnds extend_ends from TetraStereo.Engine.RingValenceLeaves
open private RawMolecule.canonicalChildren_atom_count RawMolecule.canonicalChildren_atom_ring_count
  from TetraStereo.OneCenter.ProductionCIPMultiplicity
open private Marked plain assemble_marked recover_marks same_numbers from TetraStereo.Engine.RingValenceRankTotal
open private duplicateSlots from TetraStereo.Engine.RingAuxiliaryClosureChoice
open private first from TetraStereo.Engine.RingAlkeneRefinement

/-- Physical graph conditions, independent of construction root, child sorting,
isotope mass and the choice of a mixed precedence. -/
structure Domain (m : RawMolecule) (many : Nat → Bool) : Prop where
  admit : m.Admissible
  separated : Separated m many
  multiple : ∀ p q, 2 ≤ m.bondOrder p q → many (m.atomZAt q) = true ∧
    m.mancudeRule1aLabelAuthoritative? p q = some ⟨m.atomZAt q,1⟩

private def multipleOK (m : RawMolecule) (many : Nat → Bool) (a b : Nat) :=
  2 ≤ m.bondOrder a b → many (m.atomZAt b) = true ∧
    m.mancudeRule1aLabelAuthoritative? a b = some ⟨m.atomZAt b,1⟩

private instance (m : RawMolecule) (many : Nat → Bool) (a b : Nat) : Decidable (multipleOK m many a b) := by
  unfold multipleOK
  infer_instance

private def degree (m : RawMolecule) (a : Nat) :=
  (Finset.univ.filter (fun b : Fin m.atomCount => 0 < m.bondOrder a b)).card

/-- Check the physical conditions once, without constructing any digraph. -/
def accepts (m : RawMolecule) (many : Nat → Bool) : Bool :=
  m.admissible? && decide (∀ a : Fin m.atomCount, many (m.atomZAt a) = decide (1 < degree m a)) &&
    decide (∀ a b : Fin m.atomCount, multipleOK m many a b)

private theorem bound_of_edge {m : RawMolecule} (ad : m.Admissible) {a b} (h : 0 < m.bondOrder a b) :
    b < m.atomCount := m.neighbor_lt_atomCount_of_bondOrder_pos ad.1 a b (by rintro rfl; simp [bondOrder] at h) h

private theorem degree_iff {m : RawMolecule} (ad : m.Admissible) (a : Nat) : 1 < degree m a ↔ TwoNeighbors m a := by
  unfold degree
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨x,hx,y,hy,ne⟩
    exact ⟨x,y,fun h => ne (Fin.ext h),(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩
  · rintro ⟨x,y,ne,hx,hy⟩
    exact ⟨⟨x,bound_of_edge ad hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,
      ⟨y,bound_of_edge ad hy⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,fun h => ne (congrArg Fin.val h)⟩

theorem accepts_domain {m many} (ok : accepts m many = true) : Domain m many := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ad,sep⟩,pi⟩ := ok
  have admit := m.admissible?_eq_true_iff.mp ad
  refine ⟨admit,?_,?_⟩
  · intro a ha
    rw [sep ⟨a,ha⟩,decide_eq_true_eq,degree_iff admit]
  · intro a b h
    have pos : 0 < m.bondOrder a b := lt_of_lt_of_le (by decide : 0 < 2) h
    exact pi ⟨a,bound_of_edge admit ((m.bondOrder_symm ..) ▸ pos)⟩ ⟨b,bound_of_edge admit pos⟩ h

theorem domain_accepts {m many} (h : Domain m many) : accepts m many = true := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨m.admissible?_eq_true_iff.mpr h.admit,?_⟩, fun a b => h.multiple a b⟩
  intro a
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,degree_iff h.admit,h.separated _ a.isLt]

open private supportedBy from TetraStereo.Engine.RingAlkeneConfiguration

def carbonOrOxygen (z : Nat) := z == 6 || z == 8

/-- All fully written graphs admitted by the isotope-aware alkene reader
with ordinary multiple-bond atomic labels pass the valence test. This
covers arbitrary ring topology and all supported halogens and isotopes. -/
theorem supported_domain {m : RawMolecule} (ok : RingAlkeneConfiguration.supportedWithIsotopes m = true)
    (plainPi : ∀ a b, 2 ≤ m.bondOrder a b →
      m.mancudeRule1aLabelAuthoritative? a b = some ⟨m.atomZAt b,1⟩) : Domain m carbonOrOxygen := by
  unfold RingAlkeneConfiguration.supportedWithIsotopes supportedBy at ok
  simp only [Bool.and_eq_true] at ok
  have stereo := m.stereochemicalAdmissible?_eq_true_iff.mp ok.1.1
  have carbon (a b) (h : 2 ≤ m.bondOrder a b) : m.atomZAt b = 6 := by
    have pos : 0 < m.bondOrder a b := lt_of_lt_of_le (by decide : 0 < 2) h
    have ne : a ≠ b := by rintro rfl; exact (Nat.ne_of_gt pos) (m.bondOrder_self _)
    obtain ⟨e,he,joins⟩ := (m.bondOrder_pos_iff_exists_bond ne).mp pos
    have order := m.bondOrder_eq_kind_of_mem_connects stereo.1.1 stereo.1.2 he joins
    have kind := List.all_eq_true.mp ok.1.2 e he
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at kind
    rcases kind with single | ⟨⟨_,src⟩,dst⟩
    · rw [order,single] at h; contradiction
    · simp only [RawBond.connects,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at joins
      rcases joins with ⟨_,rfl⟩ | ⟨rfl,_⟩ <;> assumption
  refine ⟨stereo.1,?_,fun a b h => ⟨by simp [carbonOrOxygen,carbon a b h],plainPi a b h⟩⟩
  intro i hi
  let atom := m.atoms[i]'hi
  have lookup : m.atoms[i]? = some atom := List.getElem?_eq_getElem hi
  have z : m.atomZAt i = atom.element.atomicNumber := by
    simp [atomZAt,atomAt?,RawMolecule.listGet?_eq_getElem?,lookup]
  have checked := List.all_eq_true.mp ok.2 (atom,i) (List.mk_mem_zipIdx_iff_getElem?.mpr lookup)
  simp only [Bool.and_eq_true] at checked
  have val := checked.2
  by_cases isC : atom.element = .C
  · simp [isC] at val
    have length : 3 ≤ (m.writtenNeighbors i).length := val.2
    have card := m.writtenNeighbors_length_eq_bondedAtomFinset_card stereo.2 i hi
    have large : 1 < (m.bondedAtomFinset i).card := by omega
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp large
    exact iff_of_true (by simp [carbonOrOxygen,z,isC,Element.atomicNumber])
      ⟨x,y,ne,(m.mem_bondedAtomFinset_iff i x).mp hx |>.2,(m.mem_bondedAtomFinset_iff i y).mp hy |>.2⟩
  · have notC : m.atomZAt i ≠ 6 := by cases e : atom.element <;> simp_all [Element.atomicNumber]
    have small (j : Nat) : m.bondOrder i j ≤ 1 := by
      by_contra! high
      exact notC (carbon j i (by rw [m.bondOrder_symm]; exact high))
    have incident : m.incidentBondOrderSum i = degree m i := by
      rw [OrdinaryHydrogenSpellings.Production.native_incident_eq_graph_sum m stereo.1 ⟨i,hi⟩]
      unfold degree
      rw [Finset.card_eq_sum_ones,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      have scalar (k : Nat) (h : k ≤ 1) : k = (if 0 < k then 1 else 0) := by split_ifs <;> omega
      exact scalar _ (small b)
    rw [← degree_iff stereo.1,← incident,z]
    cases e : atom.element <;> simp [e,carbonOrOxygen,Element.atomicNumber] at val ⊢ <;> omega

theorem nonmancude_domain {m : RawMolecule} (ok : RingAlkeneConfiguration.supportedWithIsotopes m = true)
    (empty : m.localizedMancudeEdges = []) : Domain m carbonOrOxygen :=
  supported_domain ok (fun _ _ _ => by simp [mancudeRule1aLabelAuthoritative?,empty,containsUndirectedEdge])

inductive Reached (m : RawMolecule) : CanonicalBranchNode → Prop where
  | root (a : Fin m.atomCount) : Reached m (canonicalCenterRoot a)
  | child {p q} : Reached m p → q ∈ m.canonicalChildren p → Reached m q

private structure Facts (m : RawMolecule) (many : Nat → Bool) (n : CanonicalBranchNode) : Prop where
  head : n.history.head? = some n.atom
  valid : n.atom < m.atomCount
  ends : n.provenance = .realAtom → UsedEnds m n
  heavy : n.forcedLeaf = true → many (m.atomZAt n.atom) = true
  label : m.canonicalRule1aLabelAuthoritative? n = some (plain m n)

private theorem facts {m many n} (dom : Domain m many) (path : Reached m n) : Facts m many n := by
  induction path with
  | root a => exact ⟨rfl,a.isLt,by simp [UsedEnds,canonicalCenterRoot],by simp [canonicalCenterRoot,CanonicalBranchNode.forcedLeaf],rfl⟩
  | @child p q _ child ih =>
    have data := LocalizedGenericMarkedRecalculation.mem_canonicalChildren m p q child
    have head : q.history.head? = some q.atom := by simp [data.1]
    have valid := data.2.2 (fun b hb => ⟨(dom.admit.1 b hb).1,(dom.admit.1 b hb).2.1⟩)
    have real : p.provenance = .realAtom := by
      cases h : p.provenance <;> simp_all [canonicalChildren,CanonicalBranchNode.forcedLeaf]
    have count := RawMolecule.canonicalChildren_atom_count m p q.atom real dom.admit.1 dom.admit.2 ih.head
    have seen : 0 < (m.canonicalChildren p).countP (fun c => c.atom == q.atom) :=
      List.countP_pos_iff.mpr ⟨q,child,by simp⟩
    have edge := m.canonicalBondOrder_pos_imp_bondOrder_pos p q.atom ih.head (by omega)
    refine ⟨head,valid,fun live => extend_ends (ih.ends real) child
      (data.2.1 (by simp [CanonicalBranchNode.forcedLeaf,live])) edge,?_,?_⟩
    · intro leaf
      cases tag : q.provenance with
      | realAtom => simp [CanonicalBranchNode.forcedLeaf,tag] at leaf
      | phantom d => exact False.elim (m.canonicalChildren_provenance_ne_phantom p q child d tag)
      | multipleBondDuplicate d =>
        exact (dom.multiple _ _ (m.canonicalChildren_multipleBondDuplicate_bondOrder_ge_two p q ih.head child d tag)).1
      | ringDuplicate d =>
        apply (dom.separated q.atom valid).mpr
        by_contra tip
        obtain ⟨old,_,away⟩ := m.canonicalChildren_ringDuplicate_data p q ih.head child d tag
        have back := ((ih.ends real q.atom old away tip p.atom ((m.bondOrder_symm ..) ▸ edge)).2 rfl)
        have cnt := RawMolecule.canonicalChildren_atom_ring_count m p q.atom real dom.admit.1 dom.admit.2 ih.head
        rw [if_neg away.symm,if_neg (by simp [back])] at cnt
        simpa [tag] using List.countP_eq_zero.mp cnt q child
    · cases tag : q.provenance with
      | realAtom | ringDuplicate => simp [canonicalRule1aLabelAuthoritative?,tag,plain]
      | phantom d => exact False.elim (m.canonicalChildren_provenance_ne_phantom p q child d tag)
      | multipleBondDuplicate d =>
        simpa [canonicalRule1aLabelAuthoritative?,tag,plain,m.canonicalChildren_parent_eq p q child] using
          (dom.multiple _ _ (m.canonicalChildren_multipleBondDuplicate_bondOrder_ge_two p q ih.head child d tag)).2

/-- This tests both kinds of duplicates at once. A real atom of a many-neighbour
element always emits a child, even when the remaining neighbour is a ring return. -/
theorem decode {m many n} (dom : Domain m many) (path : Reached m n) :
    n.forcedLeaf = (many (m.atomZAt n.atom) && (m.canonicalChildren n).isEmpty) := by
  have info := facts dom path
  cases leaf : n.forcedLeaf with
  | true => simp [info.heavy leaf,canonicalChildren,leaf]
  | false =>
    cases marked : many (m.atomZAt n.atom) with
    | false => rfl
    | true =>
      obtain ⟨x,y,diff,hx,hy⟩ := (dom.separated _ info.valid).mp marked
      have real : n.provenance = .realAtom := by
        cases tag : n.provenance <;> simp_all [CanonicalBranchNode.forcedLeaf]
      have someChild (a : Nat) (raw : 0 < m.bondOrder n.atom a) (away : a ≠ n.parent) :
          (m.canonicalChildren n).isEmpty = false := by
        have pos := AuthoritativeCIPValenceBondingNumber.canonicalBondOrder_pos_of_bondOrder_pos m n a raw
        have count := RawMolecule.canonicalChildren_atom_count m n a real dom.admit.1 dom.admit.2 info.head
        rw [if_neg away,Nat.sub_zero] at count
        cases eqn : m.canonicalChildren n with
        | nil => simp [eqn] at count; omega
        | cons => rfl
      by_cases hit : x = n.parent
      · simp [someChild y hy (by grind)]
      · simp [someChild x hx hit]

open private Support Entry Marked.mk from TetraStereo.Engine.RingValenceRankTotal

private theorem empty_at {m : RawMolecule} {n} (term : m.canonicalTerminal n = true) :
    (m.canonicalChildren n).isEmpty = true := by
  cases leaf : n.forcedLeaf <;> simp_all [canonicalTerminal,canonicalChildren]

private theorem root_data {m many n} (dom : Domain m many) (path : Reached m n)
    {obs key} (hit : m.canonicalRootKeyAuthoritativeWithRule1b? obs n true = some key) :
    key.sourceNodes = [[([],n)]] ∧ key.rule1a = [[([],plain m n)]] := by
  unfold canonicalRootKeyAuthoritativeWithRule1b? at hit
  rw [(facts dom path).label] at hit
  cases e : obs n <;> simp [e] at hit
  subst key
  exact ⟨rfl,rfl⟩

private theorem root_mark {m many n} (dom : Domain m many) (path : Reached m n)
    {obs key} (term : m.canonicalTerminal n = true)
    (hit : m.canonicalRootKeyAuthoritativeWithRule1b? obs n true = some key) : Marked m many key := by
  obtain ⟨nodes,z⟩ := root_data dom path hit
  have top := decode dom path
  rw [empty_at term,Bool.and_true] at top
  apply Marked.mk
  · rw [nodes,z]; rfl
  · exact ⟨n,by simp [Entry,nodes]⟩
  intro a u mem
  obtain ⟨rfl,rfl⟩ : a = [] ∧ u = n := by simpa [Entry,nodes] using mem
  simp [top,Support,Entry,nodes]

private theorem marked {m many} (dom : Domain m many) (late : Later) (obs : CanonicalBranchNode → Option Nat)
    (fuel : Nat) {n key} (path : Reached m n) (hit : build late m obs fuel n = some key) : Marked m many key := by
  induction fuel generalizing n key with
  | zero =>
    cases term : m.canonicalTerminal n with
    | false => simp [build,term] at hit
    | true => exact root_mark dom path term (by simpa [build,term] using hit)
  | succ k ih =>
    cases root : m.canonicalRootKeyAuthoritativeWithRule1b? obs n true with
    | none => simp [build,root] at hit
    | some base =>
      cases term : m.canonicalTerminal n with
      | true =>
        simp [build,root,term] at hit
        subst key
        exact root_mark dom path term root
      | false =>
        by_cases w : (m.canonicalChildren n).length ≤ authoritativeChildSlots
        · cases gathered : (m.canonicalChildren n).mapM (build late m obs k) with
          | none => simp [build,root,term,w,guard,gathered] at hit
          | some ks =>
            simp [build,root,term,w,guard,gathered] at hit
            subst key
            obtain ⟨nodes,z⟩ := root_data dom path root
            apply assemble_marked nodes z
            · intro child member
              have old := (List.perm_insertionSort ..).mem_iff.mp member
              obtain ⟨u,mem,h⟩ := RingRetainedUnitPass.forOutput gathered old
              exact ih (.child path mem) h
            · have len := (CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ gathered).length_eq
              have sorted := (List.perm_insertionSort (first late) ks).length_eq
              have empty {α : Type} (xs : List α) : xs.isEmpty = (xs.length == 0) := by cases xs <;> rfl
              simpa only [empty,sorted,← len] using decode dom path
        · simp [build,root,term,w,guard] at hit

/-- Any complete atomic tie forces corresponding copy flags to agree,
even when the two full-key sorts use different lower-priority rules. -/
theorem tied_slots {m many} (dom : Domain m many) {late₁ late₂ obs₁ obs₂ k₁ k₂ n₁ n₂ a b}
    (p₁ : Reached m n₁) (p₂ : Reached m n₂)
    (left : build late₁ m obs₁ k₁ n₁ = some a) (right : build late₂ m obs₂ k₂ n₂ = some b)
    (tie : compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a = .eq) :
    duplicateSlots a = duplicateSlots b := by
  have l := marked dom _ _ _ p₁ left
  have r := marked dom _ _ _ p₂ right
  rw [recover_marks l,recover_marks r,same_numbers l r tie]

end TetraStereo.Engine.RingAlkeneValence
assert_kernel_only TetraStereo.Engine.RingAlkeneValence.decode
assert_kernel_only TetraStereo.Engine.RingAlkeneValence.tied_slots
assert_kernel_only TetraStereo.Engine.RingAlkeneValence.accepts_domain
assert_kernel_only TetraStereo.Engine.RingAlkeneValence.nonmancude_domain
