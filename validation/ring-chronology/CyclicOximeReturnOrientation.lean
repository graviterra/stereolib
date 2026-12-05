import CyclicOximeAuxiliaryRanks

namespace CyclicOximeReturnOrientation
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary
open CyclicOximeSparseStem CyclicOximeOccurrenceStem CyclicOximeTerminalInventory
open private coreTree? compareInCoreTree? compareProjectedRays? incidentAt? source from TetraStereo.Engine.RingAlkeneAuxiliary

private def continued : Nat → Layer → Layer
  | 0,s => s
  | k+1,s => prefixCanonicalAtomicLayer 0 (continued k s)

private theorem stem_append (k : Nat) (s : Layer) :
    stem k [s] = stem k [] ++ [continued k s] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stem,continued,ih]

private theorem stem_length (k : Nat) : (stem k []).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stem,ih]

private theorem extra_sphere (d : Nat) (pre rest : Layers) (next : Layer) :
    firstAt d (pre ++ next :: rest) pre = some (d+pre.length,.gt) := by
  induction pre generalizing d with
  | nil => rfl
  | cons x xs ih =>
    have tie : compareSparseCanonicalLayer compareCIPAtomicLabel x x = .eq := by
      letI := TetraStereo.Examples.CanonicalBranchNaturality.compareCIPAtomicLabel_transCmp
      unfold compareSparseCanonicalLayer compareSparseCanonicalEntry compareCanonicalPath
      exact Std.ReflCmp.compare_self
    simp [firstAt,tie,ih,Nat.add_comm,Nat.add_left_comm]

/-- When rerooted at the opposite CH, both arms return to that atom.
The live CH still has C,C,H in its next sphere, at arbitrary stem depth.
The carbon closure stops one sphere earlier. -/
theorem return_sphere {k : Nat} {a b : Layers}
    (live : a.take (k+2) = atom 6 :: stem k [row [6,6,1]])
    (dead : b = atom 6 :: stem k []) :
    firstAt 1 a b = some (k+2,.gt) := by
  have expand := List.take_append_drop (k+2) a
  rw [live,stem_append] at expand
  rw [← expand,dead]
  have step := extra_sphere 1 (atom 6 :: stem k []) (a.drop (k+2)) (continued k (row [6,6,1]))
  simpa [List.append_assoc,stem_length,Nat.add_comm,Nat.add_left_comm] using step

private def side? (sides : List Tree) (id : Nat) : Option Tree :=
  match sides.filter (fun t => (source t).atom == id && !(source t).forcedLeaf) with
  | [t] => some t
  | _ => none

/-- Certify the reciprocal comparison used by the actual engine. Check the
two prefixes independently against the molecular C,C,H and closure patterns,
and check that both terminal occurrences name the same physical donor. -/
def certifyReturn? (m : RawMolecule) (center : Nat) (path : List Nat) (a b k : Nat) :
    Option (PLift (coreRayComparison? m center path a b [] [] = some .gt)) := do
  let tree ← (coreTree? m center []).attach
  let sides ← (incidentAt? path none tree.val).attach
  let left ← (side? sides.val a).attach
  let right ← (side? sides.val b).attach
  let realTip ← peel? m k left.val
  let duplicate ← peel? m k right.val
  guard ((source realTip.val).atom == center && (source realTip.val).provenance == .realAtom &&
    (source duplicate.val).atom == center && (source duplicate.val).provenance == .ringDuplicate 0 &&
    decide (Inventory m realTip.val [6,6,1]) && decide (Inventory m duplicate.val []))
  let x ← (RingCoreCopies.rayKey? m left.val).attach
  let y ← (RingCoreCopies.rayKey? m right.val).attach
  if ok : a ≠ b ∧ x.val.rule1a.take (k+2) = atom 6 :: stem k [row [6,6,1]] ∧
      y.val.rule1a = atom 6 :: stem k [] then
    return ⟨by
      have ord := (firstAt_order 1 x.val.rule1a y.val.rule1a).symm
      rw [return_sphere ok.2.1 ok.2.2] at ord
      have ray (id : Nat) (t : Tree) (hit : side? sides.val id = some t) :
          (do
            let [u] := sides.val.filter (fun v => (source v).atom == id && !(source v).forcedLeaf) | none
            RingCoreCopies.rayKey? m u) = RingCoreCopies.rayKey? m t := by
        unfold side? at hit
        split at hit <;> cases hit
        rfl
      unfold coreRayComparison?
      refine Option.bind_eq_some_iff.mpr ⟨_,tree.property,?_⟩
      unfold compareInCoreTree?
      rw [RingCoreCopies.point_core]
      unfold compareProjectedRays?
      refine Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,ok.1],?_⟩
      refine Option.bind_eq_some_iff.mpr ⟨_,sides.property,?_⟩
      refine Option.bind_eq_some_iff.mpr ⟨_,(ray a _ left.property).trans x.property,?_⟩
      refine Option.bind_eq_some_iff.mpr ⟨_,(ray b _ right.property).trans y.property,?_⟩
      exact congrArg some ord⟩
  else none

end CyclicOximeReturnOrientation
assert_kernel_only CyclicOximeReturnOrientation.return_sphere
assert_kernel_only CyclicOximeReturnOrientation.certifyReturn?
