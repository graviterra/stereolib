import TetraStereo.Engine.RingCycloalkylPendant
import TetraStereo.Engine.RingOccurrenceHandParity

namespace TetraStereo.Engine.RingOximeDonorTable
open OneCenter RawMolecule RingAlkeneAuxiliary RingMonoalkeneReport.Exocyclic
open LocalizedGenericMarkedRecalculation (Geometry readback?)
open private relative_readback from TetraStereo.Engine.RingOccurrenceHandParity
open private trace? hydrogens carbons from TetraStereo.Engine.RingMonoalkeneReport
open private coreTree? saturatedArmKey? saturatedTreesIn? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Supply the same physical hand in any ordering of these four ligands. -/
private def withHand (base : List Nat) (h : RS) (other : RingAlkeneDonors.Hands) : RingAlkeneDonors.Hands :=
  fun row => if base.length = 4 ∧ base.Nodup ∧ base.Perm row then
    some (if permutationIsEven base = permutationIsEven row then h else h.swap)
  else other row

private def Realizes (g : Geometry) (read : RingAlkeneDonors.Hands) :=
  ∀ row h, read row = some h → readback? g row = some h

private theorem withHand_realized {g base h read} (old : Realizes g read) (atBase : readback? g base = some h) :
    Realizes g (withHand base h read) := by
  intro row v hit
  unfold withHand at hit
  split at hit
  next ok =>
    rw [relative_readback g ok.2.2 ok.1 ok.2.1,atBase]
    split <;> simp_all
  next => exact old _ _ hit

private def result (h : RS) : RingRetainedStereoDecision.Result :=
  ⟨some .fixedPair,if h == .R then 2 else -2⟩

private def allHands (test : RingAlkeneDonors.Hands → Bool) :
    List (List Nat) → RingAlkeneDonors.Hands → Bool
  | [],read => test read
  | r :: rows,read => allHands test rows (withHand r .R read) && allHands test rows (withHand r .S read)

private theorem allHands_realized {test rows read g} (pass : allHands test rows read)
    (ready : ∀ r ∈ rows, (readback? g r).isSome) (valid : Realizes g read) :
    ∃ f, test f = true ∧ Realizes g f := by
  induction rows generalizing read with
  | nil => exact ⟨_,pass,valid⟩
  | cons r rs ih =>
    obtain ⟨h,atR⟩ := Option.isSome_iff_exists.mp (ready r (by simp))
    have both := Bool.and_eq_true_iff.mp pass
    cases h
    · exact ih both.1 (fun s hs => ready s (by simp [hs])) (withHand_realized valid atR)
    · exact ih both.2 (fun s hs => ready s (by simp [hs])) (withHand_realized valid atR)

/-- Test the first deciding rule and its sign, in both main donor hands and
every combination of the other physical hands. An unlisted frame has no reader. -/
def agrees (depth : Nat) (p : ForkTrees) (main : List Nat) (others : List (List Nat)) : Bool :=
  [RS.R,.S].all fun h => allHands (fun read =>
    RingAlkeneDonors.compareHands? depth p.left p.right read == some (result h))
    others (withHand main h (fun _ => none))

theorem comparison {depth p main others} (pass : agrees depth p main others) (g : Geometry)
    {h} (donor : readback? g main = some h) (ready : ∀ r ∈ others, (readback? g r).isSome) :
    RingAlkeneDonors.compareTrees? depth p.left p.right g = some (result h) := by
  have mem : h ∈ [RS.R,.S] := by cases h <;> simp
  have all := List.all_eq_true.mp pass h mem
  obtain ⟨f,hf,valid⟩ := allHands_realized all ready
    (withHand_realized (old := fun _ _ h => by contradiction) donor)
  exact RingAlkeneDonors.compareHands_realized g valid (beq_iff_eq.mp hf)

/-- Trace both directions of a saturated methyl-substituted side ring.
For adjacent substitution one arc has no interior methylene. -/
def methylCycle? (m : RawMolecule) (f : RingFace) (opposite : Bool) :
    Option (List Nat × Nat × Nat) := do
  let (stem,entry) ← trace? m m.atomCount f.center f.alkyl
  let [a,b] := (carbons m entry).erase (stem.getLast?.getD f.center) | none
  let (xs,far) ← trace? m m.atomCount entry a
  let (ys,other) ← trace? m m.atomCount entry b
  guard (far == other && (xs.length == ys.length) == opposite)
  let x := xs.getLast?.getD entry
  let y := ys.getLast?.getD entry
  let [tip] := ((carbons m far).erase x).erase y | none
  guard ((hydrogens m entry).length == 1 && (hydrogens m far).length == 1 &&
    (carbons m tip) == [far] && (hydrogens m tip).length == 3 &&
    decide (([f.center,entry,far,tip] ++ stem ++ xs ++ ys).Nodup))
  return (stem,entry,far)

private def pendant? (m : RawMolecule) (f : RingFace) : Option (List (List Nat)) := do
  let (_,entry,far) ← methylCycle? m f true
  return [m.writtenNeighbors entry,m.writtenNeighbors far]

/-- Compute complete donor trees from both raw imine arms. Both imine-copy
choices must yield the same trees. The retained rows must be measurable at read time. -/
def requiredRows? (m : RawMolecule) (i n : Nat) (f : RingFace) : Option (List (List Nat)) := do
  guard (m.atoms.all fun a => a.tetrahedral?.isNone)
  let others ← pendant? m f
  let left ← saturatedArmKey? m i f.nearA
  let right ← saturatedArmKey? m i f.nearB
  guard (compareCanonicalBranchKeys? left right == some .eq)
  let tree ← coreTree? m i [(i,n)]
  let p ← RingCoreCopies.projectionConsensus? [(i,n)] tree (saturatedTreesIn? m i f.nearA f.nearB)
  let (path,_) ← trace? m m.atomCount i f.nearA
  let main ← invariantDonorOrder? m i (path ++ [f.center]) [(i,n)]
  guard (agrees (m.atomCount+2) p main others)
  return others

/-- A successful raw admission supplies the main donor order and one common
tree pair for every allowed imine-copy projection. On every geometry with
the required hands, the full comparison first decides at Rule 5. -/
theorem requiredRows_sound {m i n f rows} (accepted : requiredRows? m i n f = some rows) :
    ∃ tree p path stop main,
      coreTree? m i [(i,n)] = some tree ∧
      (∀ chosen, chosen.Sublist [(i,n)] → saturatedTreesIn? m i f.nearA f.nearB
        (RingCoreCopies.project (RingCoreCopies.joins [(i,n)]) (RingCoreCopies.joins chosen) tree) = some p) ∧
      trace? m m.atomCount i f.nearA = some (path,stop) ∧
      invariantDonorOrder? m i (path ++ [f.center]) [(i,n)] = some main ∧
      ∀ (g : Geometry) h, readback? g main = some h → (∀ r ∈ rows, (readback? g r).isSome) →
        RingAlkeneDonors.compareTrees? (m.atomCount+2) p.left p.right g = some (result h) := by
  unfold requiredRows? at accepted
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨rs,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  iterate 3 obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨tree,root,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨p,views,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨path,stop⟩,route,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨main,order,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,ok,out⟩ := Option.bind_eq_some_iff.mp rest
  cases out
  have pass : agrees (m.atomCount+2) p main rows := by
    unfold guard at ok
    split at ok <;> simp_all
  exact ⟨_,_,_,_,_,root,(RingCoreCopies.projectionConsensus_iff ..).mp views,route,order,
    fun g _ h r => comparison pass g h r⟩

end TetraStereo.Engine.RingOximeDonorTable
assert_kernel_only TetraStereo.Engine.RingOximeDonorTable.comparison
assert_kernel_only TetraStereo.Engine.RingOximeDonorTable.requiredRows?
assert_kernel_only TetraStereo.Engine.RingOximeDonorTable.requiredRows_sound
