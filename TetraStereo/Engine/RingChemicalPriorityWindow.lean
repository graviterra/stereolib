import TetraStereo.Engine.RingRule1aWindow
import TetraStereo.Engine.RingChemicalPriority
import TetraStereo.OneCenter.RawLocalizedChildCopyTransport

/-! Direct interpretation of the finite-window argument on the actual fallible
molecular builder. The total label's default is never used by a successful read. -/
namespace TetraStereo.Engine.RingChemicalPriorityWindow

open OneCenter RingChemicalPriority RingRule1aWindow Certificate.CanonicalSphereKey
open OneCenter.RawMolecule

def atomicLabel (m : RawMolecule) (c : CanonicalRerootCursor) : Nat :=
  (m.atoms[c.node.atom]?.map (fun a => a.element.atomicNumber)).getD 0

private theorem mapM_tree {α β : Type} (f : α → Option β) (g : α → β)
    (reads : ∀ x y, f x = some y → y = g x) (xs : List α) (ts : List β)
    (ok : xs.mapM f = some ts) : ts = xs.map g := by
  induction xs generalizing ts with
  | nil => simpa using ok.symm
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at ok
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons, hx, ht] at ok
      | some ys =>
        obtain rfl : y :: ys = ts := by simpa [List.mapM_cons, hx, ht] using ok
        simp [reads x y hx, ih ys ht]

theorem actual_tree_unfold {m : RawMolecule} (w d : Nat) (c : CanonicalRerootCursor)
    (t : HTree Nat) (read : atomicTree m w d c = some t) :
    t = unfoldTree (atomicLabel m) (CanonicalRerootCursor.children m) d c := by
  induction d generalizing c t with
  | zero =>
    unfold atomicTree at read
    cases ha : m.atoms[c.node.atom]? with
    | none => simp [ha] at read
    | some a =>
      by_cases hz : 0 < a.element.atomicNumber <;> simp [ha, hz, guard] at read
      simpa [unfoldTree, atomicLabel, ha] using read.symm
  | succ d ih =>
    unfold atomicTree at read
    cases ha : m.atoms[c.node.atom]? with
    | none => simp [ha] at read
    | some a =>
      by_cases hz : 0 < a.element.atomicNumber <;> simp [ha, hz, guard] at read
      by_cases width : (c.children m).length ≤ w <;> simp [width] at read
      cases ht : (c.children m).mapM (atomicTree m w d) with
      | none => simp [ht] at read
      | some ts =>
        have hts := mapM_tree (atomicTree m w d) _ ih _ _ ht
        simpa [ht, hts, unfoldTree, atomicLabel, ha] using read.symm

/-- Explicit molecular statement for supported queries. The transferred
cursors can change atom numbering and child order, including duplicate copies. -/
theorem actual_priority_transport {m m' : RawMolecule} {w r d e : Nat}
    (s t : CanonicalRerootCursor) (f g : CanonicalRerootCursor → CanonicalRerootCursor)
    (hs : AgreesOn (atomicLabel m) (CanonicalRerootCursor.children m)
      (atomicLabel m') (CanonicalRerootCursor.children m') f r s)
    (ht : AgreesOn (atomicLabel m) (CanonicalRerootCursor.children m)
      (atomicLabel m') (CanonicalRerootCursor.children m') g r t)
    (hd : r ≤ d) (he : r ≤ e) {a b a' b' : HTree Nat}
    (left : atomicTree m w r s = some a) (right : atomicTree m w r t = some b)
    (left' : atomicTree m' w d (f s) = some a') (right' : atomicTree m' w e (g t) = some b')
    (strict : ckey w r a < ckey w r b) : ckey w d a' < ckey w e b' := by
  rw [actual_tree_unfold w r s a left, actual_tree_unfold w r t b right] at strict
  rw [actual_tree_unfold w d (f s) a' left', actual_tree_unfold w e (g t) b' right']
  exact strict_priority_transport w r s t hs ht d e hd he strict

/-- On well-formed molecules without repeated bond records, the incident
bond-order row and the history-dependent effective order determine the cursor
children up to permutation, including real, ring and multiple-bond copies. -/
theorem children_perm_of_local_orders (m m' : RawMolecule) (c : CanonicalRerootCursor)
    (wf : m.WellFormed) (wf' : m'.WellFormed)
    (unique : m.BondRecordsUnique) (unique' : m'.BondRecordsUnique)
    (raw : ∀ j, m.bondOrder c.node.atom j = m'.bondOrder c.node.atom j)
    (effective : ∀ j, m.canonicalBondOrder c.node j = m'.canonicalBondOrder c.node j) :
    (c.children m).Perm (c.children m') := by
  have seeds : (m.canonicalSeedCopies c.node).Perm (m'.canonicalSeedCopies c.node) := by
    apply (List.perm_ext_iff_of_nodup (canonicalSeedCopies_nodup _ _ unique)
      (canonicalSeedCopies_nodup _ _ unique')).mpr
    rintro ⟨j,k⟩
    rw [mem_canonicalSeedCopies_iff _ _ wf, mem_canonicalSeedCopies_iff _ _ wf', raw, effective]
  have copies : (m.canonicalChildCopies c.node).Perm (m'.canonicalChildCopies c.node) := by
    rw [canonicalChildCopies_eq_filter_seed _ _ unique, canonicalChildCopies_eq_filter_seed _ _ unique']
    exact seeds.filter _
  by_cases h : c.node.forcedLeaf = true
  · simp [CanonicalRerootCursor.children, h]
  · simp only [CanonicalRerootCursor.children, h, CanonicalRerootCursor.neighbors,
      canonicalChildren]
    exact ((copies.map _).append_left _).filterMap _

/-- Raw atom numbers at the boundary and bond-order rows strictly inside the
window suffice when atom numbers and the incoming path history are retained. -/
def LocalRows (m m' : RawMolecule) : Nat → CanonicalRerootCursor → Prop
  | 0, c => atomicLabel m c = atomicLabel m' c
  | r+1, c => atomicLabel m c = atomicLabel m' c ∧
    (∀ j, m.bondOrder c.node.atom j = m'.bondOrder c.node.atom j) ∧
    (∀ j, m.canonicalBondOrder c.node j = m'.canonicalBondOrder c.node j) ∧
    ∀ child ∈ c.children m, LocalRows m m' r child

theorem local_rows_agree {m m' : RawMolecule} (wf : m.WellFormed) (wf' : m'.WellFormed)
    (unique : m.BondRecordsUnique) (unique' : m'.BondRecordsUnique)
    (r : Nat) (c : CanonicalRerootCursor) (h : LocalRows m m' r c) :
    AgreesOn (atomicLabel m) (CanonicalRerootCursor.children m)
      (atomicLabel m') (CanonicalRerootCursor.children m') id r c := by
  induction r generalizing c with
  | zero => exact h
  | succ r ih =>
    obtain ⟨hz,raw,effective,child⟩ := h
    exact ⟨hz, by simpa using children_perm_of_local_orders m m' c wf wf' unique unique' raw effective,
      fun t ht => ih t (child t ht)⟩

assert_kernel_only TetraStereo.Engine.RingChemicalPriorityWindow.actual_tree_unfold
assert_kernel_only TetraStereo.Engine.RingChemicalPriorityWindow.actual_priority_transport

assert_kernel_only TetraStereo.Engine.RingChemicalPriorityWindow.children_perm_of_local_orders
assert_kernel_only TetraStereo.Engine.RingChemicalPriorityWindow.local_rows_agree

end TetraStereo.Engine.RingChemicalPriorityWindow
