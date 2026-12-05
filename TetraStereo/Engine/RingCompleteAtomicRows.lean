import TetraStereo.Engine.RingRationalLigand
import TetraStereo.OneCenter.CIPAuthoritativeBranchDiscoveryTotality

/-! Compile the complete addressed Rule 1a projection alone. Each occurrence
gets its authoritative rational atomic label, including multicentre duplicates.
Only the existence of the supplied Rule 1b observation is needed. -/
namespace TetraStereo.Engine.RingCompleteAtomicRows
open OneCenter RawMolecule RingRationalLigand AuthoritativeCIPMoleculeCursorRanking
open private stack singleton project assemble_projection before from TetraStereo.Engine.RingRationalLigand

private def label? (m : RawMolecule) (observe : CanonicalBranchNode → Option Nat) (n : CanonicalBranchNode) : Option ℚ := do
  let z ← m.canonicalRule1aLabelAuthoritative? n
  guard (observe n).isSome
  return canonicalLabelValue z

/-- A bounded read fails on an unfinished branch, excessive child count or
undefined read. Extra terminal tables join the children of expanded nodes
before sibling sorting and count towards the same width limit. -/
def rowsAugmented? (m : RawMolecule) (read : CanonicalBranchNode → Option ℚ)
    (extra : CanonicalBranchNode → List Table) :
    Nat → CanonicalBranchNode → Option Table
  | 0,n => if m.canonicalTerminal n then (read n).map (fun z : ℚ => singleton z) else none
  | d+1,n => do
    if m.canonicalTerminal n then return singleton (← read n)
    let cs := m.canonicalChildren n
    let virtual := extra n
    guard (virtual.length + cs.length ≤ authoritativeChildSlots)
    let ts ← cs.mapM (rowsAugmented? m read extra d)
    return stack (← read n) (virtual ++ ts)

/-- Traverse the unaugmented production digraph. -/
abbrev rowsWith? (m : RawMolecule) (read : CanonicalBranchNode → Option ℚ) :=
  rowsAugmented? m read (fun _ => [])

/-- Production-profile specialization of the same addressed traversal. -/
abbrev rows? (m : RawMolecule) (observe : CanonicalBranchNode → Option Nat) :=
  rowsWith? m (label? m observe)

def completeRows (k : CanonicalBranchKey) : Option Table :=
  if k.complete then some (mapCanonicalAtomicLayers k.rule1a) else none

private theorem root {m : RawMolecule} {obs n flag} :
    (m.canonicalRootKeyAuthoritativeWithRule1b? obs n flag).bind completeRows =
      if flag then (label? m obs n).map (fun z : ℚ => singleton z) else none := by
  cases z : m.canonicalRule1aLabelAuthoritative? n <;> cases d : obs n <;> cases flag <;>
    simp [canonicalRootKeyAuthoritativeWithRule1b?,completeRows,label?,z,d]
  rfl

private theorem pack (ks : List CanonicalBranchKey) :
    ks.mapM completeRows = if ks.all (·.complete) then some (ks.map project) else none := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.mapM_cons,ih,List.all_cons,List.map_cons]
    cases h : k.complete <;> cases e : ks.all (·.complete) <;> simp [completeRows,h,project]

private theorem traverse {α β γ : Type} (f : α → Option β) (g : β → Option γ) (xs : List α) :
    xs.mapM (fun x => (f x).bind g) = (xs.mapM f).bind (fun ys => ys.mapM g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,ih]
    cases f x <;> cases xs.mapM f <;> simp

private def joinKeys (m : RawMolecule) (obs : CanonicalBranchNode → Option Nat) (n : CanonicalBranchNode)
    (ks : List CanonicalBranchKey) : Option CanonicalBranchKey := do
  let sorted ← sortCanonicalKeys? ks
  let k ← m.canonicalRootKeyAuthoritativeWithRule1b? obs n (sorted.all (·.complete))
  return assembleCanonicalBranchKey k sorted

private theorem assembled_complete (k : CanonicalBranchKey) (ks) :
    (assembleCanonicalBranchKey k ks).complete = k.complete := rfl

private theorem joined (m : RawMolecule) (obs) (n) (ks : List CanonicalBranchKey) :
    (joinKeys m obs n ks).bind completeRows = (do
      let ts ← ks.mapM completeRows
      return stack (← label? m obs n) ts) := by
  rw [pack]
  cases hs : sortCanonicalKeys? ks with
  | none =>
    have bad : ks.all (·.complete) = false := by
      cases h : ks.all (·.complete) with
      | false => rfl
      | true =>
        obtain ⟨_,hit⟩ := sortCanonicalKeys?_exists_of_all_complete ks h
        simp [hs] at hit
    simp [joinKeys,hs,bad]
  | some sorted =>
    have perm := sortCanonicalKeys?_perm _ _ hs
    have all := perm.all_eq (f := (·.complete))
    have canon := sorted_projection hs (List.Perm.refl (ks.map project))
    cases hz : m.canonicalRule1aLabelAuthoritative? n <;> cases hd : obs n <;>
      cases complete : ks.all (·.complete) <;>
      simp [joinKeys,hs,canonicalRootKeyAuthoritativeWithRule1b?,hz,hd,all,complete,completeRows,label?,assembled_complete]
    change project (assembleCanonicalBranchKey _ sorted) = stack _ (ks.map project)
    rw [assemble_projection]
    simp only [stack,canon]
    rfl

/-- Bidirectional equality, including every failure and every truncated
budget, for any graph, starting occurrence and distance observer. -/
theorem projection_eq (m : RawMolecule) (obs) (d : Nat) (n : CanonicalBranchNode) :
    rows? m obs d n = (m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs d n).bind completeRows := by
  induction d generalizing n with
  | zero => exact (root (m := m) (obs := obs) (n := n) (flag := m.canonicalTerminal n)).symm
  | succ d ih =>
    by_cases leaf : m.canonicalTerminal n
    · simp only [rows?,rowsWith?,rowsAugmented?,buildCanonicalBranchKeyAuthoritativeWithRule1b,leaf,ite_true,root]
      cases label? m obs n <;> rfl
    · by_cases width : (m.canonicalChildren n).length ≤ authoritativeChildSlots
      · simp only [rows?,rowsWith?,rowsAugmented?,buildCanonicalBranchKeyAuthoritativeWithRule1b,leaf,ite_false,not_lt_of_ge width,
          List.length_nil,Nat.zero_add,List.nil_append,width,guard,pure,bind,Option.bind_some,Bool.false_eq_true,ite_true]
        unfold rows? rowsWith? at ih
        rw [funext ih]
        rw [traverse]
        cases h : (m.canonicalChildren n).mapM (m.buildCanonicalBranchKeyAuthoritativeWithRule1b obs d) with
        | none => rfl
        | some ks => exact (joined m obs n ks).symm
      · simp [rows?,rowsWith?,rowsAugmented?,buildCanonicalBranchKeyAuthoritativeWithRule1b,leaf,width,lt_of_not_ge width]

end TetraStereo.Engine.RingCompleteAtomicRows
assert_kernel_only TetraStereo.Engine.RingCompleteAtomicRows.projection_eq
