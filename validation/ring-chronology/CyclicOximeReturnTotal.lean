import CyclicOximeKeyTotal
import RingReturnWalk

namespace CyclicOximeReturnTotal
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCoreCopies RingAlkeneAuxiliary
open CyclicOximeReturnOrientation CyclicOximeOccurrenceStem CyclicOximeTerminalInventory
open private coreTree? incidentAt? source from TetraStereo.Engine.RingAlkeneAuxiliary
open private side? from CyclicOximeReturnOrientation

/-- Observable topology at the two incidences. Neither compiled ray keys
nor their priority rows are fields of this certificate. -/
structure ReturnPaths (m : RawMolecule) (center : Nat) (path : List Nat) (a b k : Nat) where
  tree : Tree
  sides : List Tree
  left : Tree
  right : Tree
  liveTip : Tree
  closureTip : Tree
  built : coreTree? m center [] = some tree
  reached : incidentAt? path none tree = some sides
  first : side? sides a = some left
  second : side? sides b = some right
  distinct : a ≠ b
  livePath : Path m k left liveTip
  closurePath : Path m k right closureTip
  liveID : (source liveTip).atom = center
  real : (source liveTip).provenance = .realAtom
  closureID : (source closureTip).atom = center
  duplicate : (source closureTip).provenance = .ringDuplicate 0
  liveChildren : Inventory m liveTip [6,6,1]
  noChildren : Inventory m closureTip []

/-- On every graph admitted by the raw cyclic oxime reader, these local
path witnesses guarantee success of the previous executable return checker,
including its key compilation, inventory and sparse-row guards. -/
theorem accepted {m i j f center path a b k} (frame : RingCyclicOxime.frame? m i j = some f)
    (w : ReturnPaths m center path a b k) : (certifyReturn? m center path a b k).isSome := by
  obtain ⟨x,hx,_⟩ := CyclicOximeKeyTotal.raw_key_total frame w.left
  obtain ⟨y,hy,_⟩ := CyclicOximeKeyTotal.raw_key_total frame w.right
  have rows := RingReturnTerminal.prefixes w.livePath w.closurePath w.liveChildren w.noChildren hx hy
  have att {α : Type} {o : Option α} {v : α} (h : o = some v) : o.attach = some ⟨v,h⟩ := Option.attach_eq_some ..
  simp only [certifyReturn?,att w.built,att w.reached,att w.first,att w.second,Option.bind_eq_bind,Option.bind_some,
    RingReturnWalk.peel_complete w.livePath,RingReturnWalk.peel_complete w.closurePath,w.liveID,w.real,
    w.closureID,w.duplicate,beq_self_eq_true,w.liveChildren,w.noChildren,decide_true,Bool.and_self,guard,if_true,
    Option.pure_def,att hx,att hy,rows.1,rows.2,and_self]
  rw [dif_pos ⟨w.distinct, trivial⟩]
  rfl

/-- The strict production comparison and its sphere both follow from the
occurrence paths. The caller supplies no successful key reads. -/
theorem orientation {m i j f center path a b k} (frame : RingCyclicOxime.frame? m i j = some f)
    (w : ReturnPaths m center path a b k) :
    coreRayComparison? m center path a b [] [] = some .gt ∧
    ∃ x y, rayKey? m w.left = some x ∧ rayKey? m w.right = some y ∧
      CyclicOximeSparseStem.firstAt 1 x.rule1a y.rule1a = some (k+2,.gt) := by
  obtain ⟨cert,_⟩ := Option.isSome_iff_exists.mp (accepted frame w)
  obtain ⟨x,hx,_⟩ := CyclicOximeKeyTotal.raw_key_total frame w.left
  obtain ⟨y,hy,_⟩ := CyclicOximeKeyTotal.raw_key_total frame w.right
  obtain ⟨l,r⟩ := RingReturnTerminal.prefixes w.livePath w.closurePath w.liveChildren w.noChildren hx hy
  exact ⟨cert.down,x,y,hx,hy,return_sphere l r⟩

/-- Look for the two structurally specified paths and local atom inventories
directly. The returned value carries the structural hypotheses. -/
def discover? (m : RawMolecule) (center : Nat) (path : List Nat) (a b k : Nat) :
    Option (ReturnPaths m center path a b k) := do
  let tree ← (coreTree? m center []).attach
  let sides ← (incidentAt? path none tree.val).attach
  let left ← (side? sides.val a).attach
  let right ← (side? sides.val b).attach
  let u ← peel? m k left.val
  let v ← peel? m k right.val
  if ok : a ≠ b ∧ (source u.val).atom = center ∧ (source u.val).provenance = .realAtom ∧
      (source v.val).atom = center ∧ (source v.val).provenance = .ringDuplicate 0 ∧
      Inventory m u.val [6,6,1] ∧ Inventory m v.val [] then
    return ⟨_,_,_,_,_,_,tree.property,sides.property,left.property,right.property,ok.1,u.property,v.property,
      ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1,ok.2.2.2.2.2.2⟩
  else none

/-- Extract exactly the local topology inspected by a successful old checker. -/
theorem necessary {m center path a b k} (ok : (certifyReturn? m center path a b k).isSome) :
    Nonempty (ReturnPaths m center path a b k) := by
  obtain ⟨_,run⟩ := Option.isSome_iff_exists.mp ok
  unfold certifyReturn? at run
  obtain ⟨tree,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨sides,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨left,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨right,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨u,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨v,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,g,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  split at run <;> try contradiction
  rename_i h
  simp [guard] at g
  exact ⟨⟨_,_,_,_,_,_,tree.property,sides.property,left.property,right.property,h.1,u.property,v.property,
    by tauto,by tauto,by tauto,by tauto,by tauto,by tauto⟩⟩

private theorem discovered {m center path a b k} (w : ReturnPaths m center path a b k) :
    (discover? m center path a b k).isSome := by
  have att {α : Type} {o : Option α} {v : α} (h : o = some v) : o.attach = some ⟨v,h⟩ := Option.attach_eq_some ..
  simp only [discover?,att w.built,att w.reached,att w.first,att w.second,Option.bind_eq_bind,Option.bind_some,
    RingReturnWalk.peel_complete w.livePath,RingReturnWalk.peel_complete w.closurePath]
  rw [dif_pos ⟨w.distinct,w.liveID,w.real,w.closureID,w.duplicate,w.liveChildren,w.noChildren⟩]
  rfl

/-- On all admitted inputs, reading only the topology has exactly the same
acceptance domain as compiling and testing the two complete keys. -/
theorem agrees {m i j f center path a b k} (frame : RingCyclicOxime.frame? m i j = some f) :
    (discover? m center path a b k).isSome = (certifyReturn? m center path a b k).isSome := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro success
    obtain ⟨w,_⟩ := Option.isSome_iff_exists.mp success
    exact accepted frame w
  · intro success
    exact (necessary success).elim discovered

end CyclicOximeReturnTotal
assert_kernel_only CyclicOximeReturnTotal.accepted
assert_kernel_only CyclicOximeReturnTotal.orientation
assert_kernel_only CyclicOximeReturnTotal.agrees
