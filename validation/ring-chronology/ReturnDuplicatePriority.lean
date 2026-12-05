import TetraStereo.Engine.RingAlkeneSphereAudit
import TetraStereo.Examples.CanonicalBranchNaturality

/-! Constitutional priority of two terminal sibling copies on the same
return edge. The copies preserve distinct provenance in their source trees. -/
namespace ReturnDuplicatePriority
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open Rule1bRepresentedProfileFidelity Rule1bRepresentedAtomObservation

def closure (n : CanonicalBranchNode) (a : Nat) : CanonicalBranchNode :=
  ⟨a,n.atom,a :: n.history,.ringDuplicate (canonicalHistoryDistance n a)⟩

def piCopy (n : CanonicalBranchNode) (a : Nat) : CanonicalBranchNode :=
  ⟨a,n.atom,a :: n.history,.multipleBondDuplicate n.depth⟩

/-- Both leaves occur in the generated children whenever the two edge
seeds survive parent erasure and the target is already in the history. -/
theorem children {m : RawMolecule} {n : CanonicalBranchNode} {a : Nat}
    (live : n.forcedLeaf = false) (seen : a ∈ n.history)
    (realSeed : (a,0) ∈ m.canonicalChildCopies n) (piSeed : (a,1) ∈ m.canonicalChildCopies n) :
    closure n a ∈ m.canonicalChildren n ∧ piCopy n a ∈ m.canonicalChildren n := by
  simp only [canonicalChildren,live, Bool.false_eq_true,ite_false,List.mem_map]
  exact ⟨⟨(a,0),realSeed,by simp [closure,seen]⟩,⟨(a,1),piSeed,rfl⟩⟩

/-- Compare the actual compiled constitutional keys for the π copy (left)
and ring-closure copy (right). The traversal budget can be zero. -/
def order? (m : RawMolecule) (obs : CanonicalBranchNode → Option Nat)
    (fuel : Nat) (n : CanonicalBranchNode) (a : Nat) : Option Ordering := do
  let x ← m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs fuel (piCopy n a)
  let y ← m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs fuel (closure n a)
  compareCanonicalBranchKeys? x y

private theorem leafKey (m : RawMolecule) (obs) (f : Nat) (n : CanonicalBranchNode)
    (leaf : n.forcedLeaf = true) :
    m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs f n =
      m.canonicalRootKeyAuthoritativeWithRule1b? obs n true := by
  have terminal : m.canonicalTerminal n = true := by simp [canonicalTerminal,leaf]
  cases f <;> simp [buildCanonicalBranchKeyAuthoritativeWithRule1b,terminal]

private theorem oneLayer {α} (cmp : α → α → Ordering) (a b : α) :
    compareSparseCanonicalLayers cmp [[([],a)]] [[([],b)]] = cmp a b := by
  simp only [compareSparseCanonicalLayers,compareSparseCanonicalLayer,compareSparseCanonicalEntry,
    List.compareLex_cons_cons,compareLex,Ordering.byKey,flip,compareCanonicalPath,List.compareLex_nil_nil]
  cases cmp a b <;> rfl

/-- Atomic label first, then observed root distance, with zero mass on both
copies. A missing atomic label or distance causes both computations to refuse. -/
theorem formula (m : RawMolecule) (obs) (f : Nat) (n : CanonicalBranchNode) (a : Nat) :
    order? m obs f n a = (do
      let z ← m.mancudeRule1aLabelAuthoritative? n.atom a
      let d ← obs (piCopy n a)
      let e ← obs (closure n a)
      return (compareCIPAtomicLabel z ⟨m.atomZAt a,1⟩).then (compare e d)) := by
  unfold order?
  rw [leafKey m obs f _ (by rfl),leafKey m obs f _ (by rfl)]
  cases hz : m.mancudeRule1aLabelAuthoritative? n.atom a <;>
    cases hd : obs (piCopy n a) <;> cases he : obs (closure n a) <;>
    simp [canonicalRootKeyAuthoritativeWithRule1b?,canonicalRule1aLabelAuthoritative?,piCopy,closure,
      hz] at hd he ⊢
  all_goals simp_all [compareCanonicalBranchKeys?,compareCanonicalBranchKeys,oneLayer,compareLex,
    Ordering.byKey,compareRule1bRootDistance,flip]
  split <;> simp_all

/-- Under the represented-atom observer their root distances coincide.
The sole distinguishing constitutional observation is the π atomic label. -/
theorem represented (m : RawMolecule) (f : Nat) (n : CanonicalBranchNode) (a : Nat) :
    order? m representedRule1bObservation f n a =
      (m.mancudeRule1aLabelAuthoritative? n.atom a).map
        (fun z => compareCIPAtomicLabel z ⟨m.atomZAt a,1⟩) := by
  obtain ⟨d,h⟩ := firstNatIndex?_eq_some_of_mem a
    (List.mem_reverse.mpr (List.mem_cons_self (a := a) (l := n.history)))
  simp only [List.reverse_cons] at h
  rw [formula]
  cases hz : m.mancudeRule1aLabelAuthoritative? n.atom a <;>
    simp [representedRule1bObservation,canonicalRepresentedSphere?,piCopy,closure,h]

theorem isolated (m : RawMolecule) (f : Nat) (n : CanonicalBranchNode) (a : Nat)
    (edge : containsUndirectedEdge m.localizedMancudeEdges n.atom a = false) :
    order? m representedRule1bObservation f n a = some .eq := by
  simp [represented,mancudeRule1aLabelAuthoritative?,edge]

/-- The attachment-distance observer breaks an equal-label tie at every
return to a strictly earlier real atom. This remains true for any isotope. -/
theorem attached (m : RawMolecule) (f : Nat) (n : CanonicalBranchNode) (a : Nat)
    {xs : List Nat} (history : n.history = n.atom :: xs) (seen : a ∈ xs)
    (edge : containsUndirectedEdge m.localizedMancudeEdges n.atom a = false) :
    order? m rule1bRootDistanceObservation f n a = some .lt := by
  obtain ⟨i,hi⟩ := firstNatIndex?_eq_some_of_mem a (List.mem_reverse.mpr seen)
  have bound := firstNatIndex?_eq_some_imp_lt_length a xs.reverse i hi
  have keep := firstNatIndex?_append_eq_left_of_found a xs.reverse [n.atom] ⟨i,hi⟩
  have earlier : i < xs.length := by simpa using bound
  simp [formula,mancudeRule1aLabelAuthoritative?,edge,rule1bRootDistanceObservation,piCopy,closure,
    CanonicalBranchNode.rule1bRootDistance,canonicalHistoryDistance,CanonicalBranchNode.depth,
    history,keep,hi,compare_lt_iff_lt.mpr earlier]

/-- No third constitutional key can detect which of two equally labelled
return copies was retained. When the labels differ, the closure key itself
is a distinguishing probe. This statement compares complete ligand keys. -/
theorem probes (m : RawMolecule) (f : Nat) (n : CanonicalBranchNode) (a : Nat)
    {z : CIPAtomicLabel} (label : m.mancudeRule1aLabelAuthoritative? n.atom a = some z) :
    ∃ x y, m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation f (piCopy n a) = some x ∧
      m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation f (closure n a) = some y ∧
      ((∀ probe, compareCanonicalBranchKeys x probe = compareCanonicalBranchKeys y probe) ↔
       compareCIPAtomicLabel z ⟨m.atomZAt a,1⟩ = .eq) := by
  have result := represented m f n a
  simp only [label,Option.map_some,order?] at result
  cases hx : m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation f (piCopy n a) <;>
    cases hy : m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation f (closure n a) <;>
    simp [hx,hy] at result
  rename_i x y
  have key := compareCanonicalBranchKeys_eq_of_eq_some x y _ result
  letI := TetraStereo.Examples.CanonicalBranchNaturality.compareCanonicalBranchKeys_transCmp
  refine ⟨x,y,rfl,rfl,?_,?_⟩
  · intro all
    rw [← key,all y,TetraStereo.Examples.CanonicalBranchNaturality.compareCanonicalBranchKeys_refl]
  · intro equal probe
    exact Std.TransCmp.congr_left (key.trans equal)

end ReturnDuplicatePriority
assert_kernel_only ReturnDuplicatePriority.children
assert_kernel_only ReturnDuplicatePriority.formula
assert_kernel_only ReturnDuplicatePriority.represented
assert_kernel_only ReturnDuplicatePriority.isolated
assert_kernel_only ReturnDuplicatePriority.attached
assert_kernel_only ReturnDuplicatePriority.probes
