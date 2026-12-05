import TetraStereo.Engine.RingTwoSidedDonors
import TetraStereo.OneCenter.CanonicalComparisonFrame

/-! Transport a saturated occurrence tree to an absolute descriptor focus.
Check each old closure against its represented real occurrence along the new
path. Crossing a ring may change that occurrence or the tree itself. -/
namespace TetraStereo.Engine.RingClosureTransport
open OneCenter RawMolecule RingTwoSidedDonors RingDonorCentroid
open private RingAlkeneAuxiliary.coreTree? RingAlkeneAuxiliary.children RingAlkeneAuxiliary.source
  from TetraStereo.Engine.RingAlkeneAuxiliary

private abbrev Tree := CanonicalSourceTree
private abbrev Node := CanonicalBranchNode
private abbrev kids := RingAlkeneAuxiliary.children
private abbrev src := RingAlkeneAuxiliary.source

/-- Ancestors are the original records seen on the new traversal, in order
from its focus. A physical atom number alone cannot identify a ring visit. -/
def sameOccurrence (ancestors : List Node) (old fresh : Node) : Bool :=
  old.atom == fresh.atom && match old.provenance, fresh.provenance with
  | .realAtom,.realAtom => true
  | .ringDuplicate a,.ringDuplicate b =>
    a < old.history.tail.length && (ancestors[b]?).any fun represented =>
      represented.provenance == .realAtom && represented.atom == old.atom &&
      represented.history.reverse == CanonicalComparisonFrame.duplicateRootwardCoordinate old a
  | _,_ => false

theorem closure_exact (ancestors : List Node) (old fresh : Node)
    (ho : old.provenance = .ringDuplicate a) (hf : fresh.provenance = .ringDuplicate b) :
    sameOccurrence ancestors old fresh = true ↔ old.atom = fresh.atom ∧ a < old.history.tail.length ∧
      ∃ n, ancestors[b]? = some n ∧ n.provenance = .realAtom ∧ n.atom = old.atom ∧
        n.history.reverse = CanonicalComparisonFrame.duplicateRootwardCoordinate old a := by
  cases h : ancestors[b]? <;> simp [sameOccurrence,ho,hf,h,and_assoc]

private def child? (cs : List Tree) (n : Node) : Option Tree := do
  let [t] := cs.filter (fun c => (src c).atom == n.atom) | none
  return t

/-- Enforce a bijection of child incidences, including the terminal copies.
The output order is the molecular construction order. -/
private def align? (cs : List Tree) (ns : List Node) : Option (List (Node × Tree)) := do
  let pairs ← ns.mapM fun n => do return (n,← child? cs n)
  guard (decide ((pairs.map Prod.snd).Perm cs))
  return pairs

private theorem mapM_on_pairs (xs : List (Node × Tree)) (visit : Node × Tree → Option Tree)
    (build : Node → Option Tree) (agree : ∀ p t, visit p = some t → build p.1 = some t)
    {out : List Tree} (ok : xs.mapM visit = some out) : (xs.map Prod.fst).mapM build = some out := by
  induction xs generalizing out with
  | nil => simpa using ok
  | cons p ps ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨head,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    cases v : ps.mapM visit with
    | none => simp [v] at tail
    | some rest =>
      simp [v] at tail
      subst out
      simp [List.mapM_cons,agree p head h,ih v]

private theorem align_heads {cs ns pairs} (ok : align? cs ns = some pairs) :
    pairs.map Prod.fst = ns := by
  unfold align? at ok
  obtain ⟨ps,built,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  clear ok
  have h := CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ built
  clear * - h
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    simp [ih]

/-- Rebuild the records on the supplied incidence tree. Acceptance requires
every represented original history to match, and every expected child to be
used once. -/
def transport? (m : RawMolecule) : Nat → List Node → Node → Tree → Option Tree
  | 0,_,_,_ => none
  | d+1,anc,n,t => do
    guard (sameOccurrence anc (src t) n)
    let pairs ← align? (kids t) (m.canonicalChildren n)
    let cs ← pairs.mapM fun (next,side) => transport? m d (anc ++ [src t]) next side
    return .node n (.ofList cs)

/-- A transported tree is literally the raw construction at the new focus,
including order, parents, original-to-new closure coordinates and histories. -/
theorem transport_exact {m : RawMolecule} (d : Nat) {anc n t out}
    (ok : transport? m d anc n t = some out) : RingCoreCopies.occurrenceTree? m d n = some out := by
  induction d generalizing anc n t out with
  | zero => simp [transport?] at ok
  | succ d ih =>
    unfold transport? at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨pairs,aligned,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨cs,children,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    have built := mapM_on_pairs pairs _ (RingCoreCopies.occurrenceTree? m d)
      (fun p v h => ih (anc := anc ++ [src t]) (t := p.2) h) children
    rw [align_heads aligned] at built
    simp [RingCoreCopies.occurrenceTree?,built]

/-- Match whole incidence trees recursively, preserving each ring copy's
represented original visit. Siblings may be reordered. -/
inductive Corresponds : List Node → Tree → Tree → Prop where
  | node {anc old fresh} (matched : sameOccurrence anc (src old) (src fresh))
      (pairs : List (Tree × Tree))
      (consume : (pairs.map Prod.fst).Perm (kids old))
      (ordered : pairs.map Prod.snd = kids fresh)
      (children : ∀ p ∈ pairs, Corresponds (anc ++ [src old]) p.1 p.2) :
      Corresponds anc old fresh

private theorem pair_outputs (f : Node × Tree → Option Tree) (ps : List (Node × Tree))
    {cs : List Tree} (ok : ps.mapM f = some cs) :
    ∃ rows : List (Tree × Tree), rows.map Prod.fst = ps.map Prod.snd ∧
      rows.map Prod.snd = cs ∧ ∀ p ∈ rows, ∃ n, f (n,p.1) = some p.2 := by
  have h := CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ ok
  clear * - h
  induction h with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | @cons a b xs ys hit _ ih =>
    obtain ⟨rows,old,fresh,each⟩ := ih
    refine ⟨(a.2,b)::rows,by simp [old],by simp [fresh],?_⟩
    intro p mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨a.1,hit⟩
    · exact each _ tail

/-- In addition to being the exact fresh construction, the result is a
bijection of the supplied occurrences preserving all original closure links. -/
theorem transport_corresponds {m : RawMolecule} (d : Nat) {anc n t out}
    (ok : transport? m d anc n t = some out) : Corresponds anc t out := by
  induction d generalizing anc n t out with
  | zero => simp [transport?] at ok
  | succ d ih =>
    unfold transport? at ok
    obtain ⟨_,matched,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨pairs,align,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨cs,built,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨rows,first,second,each⟩ := pair_outputs _ _ built
    refine .node (by simpa [guard] using matched) rows ?_ (by simpa [kids,RingAlkeneAuxiliary.children] using second) ?_
    · rw [first]
      unfold align? at align
      obtain ⟨_,_,guarded⟩ := Option.bind_eq_some_iff.mp align
      obtain ⟨_,perm,same⟩ := Option.bind_eq_some_iff.mp guarded
      cases same
      simpa [guard] using perm
    · intro p mem
      obtain ⟨n,found⟩ := each p mem
      exact ih found

/-- A partial absolute-focus reader for a tree constructed elsewhere. -/
def refocus? (m : RawMolecule) (origin : Nat) (path : List Nat) := do
  guard (RingAlkeneConfiguration.supportedWithIsotopes m && m.bonds.all (fun (e : RawBond) => e.kind == ParsedBondKind.single))
  let view ← RingAlkeneAuxiliary.coreTree? m origin []
  let c ← follow? path ⟨view,none⟩
  let focus := (src c.tree).atom
  guard (focus < m.atomCount)
  let tree ← transport? m (m.atomCount+2) [] (canonicalCenterRoot focus) c.oriented
  return (focus,tree)

def fromRaw? (m : RawMolecule) (g : SpatialConfiguration) (origin : Nat) (path : List Nat) := do
  let (q,t) ← refocus? m origin path
  let p ← planAt? m q t ⟨t,none⟩
  p.labels? (LocalizedGenericMarkedRecalculation.readback? (fun i => g.positions[i]?))

theorem refocus_descriptor {m origin path q t} (ok : refocus? m origin path = some (q,t))
    (g : SpatialConfiguration) : fromRaw? m g origin path = RingTwoSidedDonors.fromRaw? m g q [] := by
  have hit := ok
  unfold refocus? at ok
  obtain ⟨_,admitted,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨view,built,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bound,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨out,moved,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  have adm : RingAlkeneConfiguration.supportedWithIsotopes m && m.bonds.all (fun (e : RawBond) => e.kind == ParsedBondKind.single) := by
    simpa [guard] using admitted
  have valid : (src c.tree).atom < m.atomCount := by simpa [guard] using bound
  have stereo : m.stereochemicalAdmissible? = true := by
    unfold RingAlkeneAuxiliary.coreTree? at built
    obtain ⟨_,guarded,_⟩ := Option.bind_eq_some_iff.mp built
    simp [guard] at guarded
    simpa using guarded.2
  have direct : RingAlkeneAuxiliary.coreTree? m (src c.tree).atom [] = some t := by
    simpa [RingAlkeneAuxiliary.coreTree?,valid,stereo] using transport_exact _ moved
  simp [fromRaw?,hit,RingTwoSidedDonors.fromRaw?,plan?,adm,direct,follow?]

end TetraStereo.Engine.RingClosureTransport
assert_kernel_only TetraStereo.Engine.RingClosureTransport.closure_exact
assert_kernel_only TetraStereo.Engine.RingClosureTransport.transport_exact
assert_kernel_only TetraStereo.Engine.RingClosureTransport.refocus_descriptor
assert_kernel_only TetraStereo.Engine.RingClosureTransport.transport_corresponds
