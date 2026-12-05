import TetraStereo.Engine.RingAlkeneEdgeReversal
import TetraStereo.Engine.RingOccurrenceOrder

namespace RingAlkeneReversalExample
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary RingDonorCentroid
open RawMolecule (CanonicalSourceTree CanonicalRule3Observation)
open LocalizedGenericMarkedRecalculation (Geometry)
open private RingAlkeneAuxiliary.coreTree? RingAlkeneAuxiliary.children RingAlkeneAuxiliary.source
  RingAlkeneAuxiliary.cut RingAlkeneAuxiliary.observer from TetraStereo.Engine.RingAlkeneAuxiliary

/-- (4-Methylcyclohexylidene)acetic acid. Ring carbon 3 bears the methyl
group, and the exocyclic bond joins ring carbon 0 to carbon 7. -/
def molecule : RawMolecule := Id.run do
  let mut atoms := List.replicate 9 (.aliphatic .C) ++ [.aliphatic .O,.aliphatic .O]
  let mut bonds : List RawBond := [⟨0,7,.double⟩,⟨8,9,.double⟩,⟨3,6,.single⟩,⟨7,8,.single⟩,⟨8,10,.single⟩]
  for i in List.range 6 do
    bonds := bonds ++ [⟨i,(i+1)%6,.single⟩]
  for (hs,v) in [0,2,2,1,2,2,3,1,0,0,1].zipIdx do
    for _ in List.range hs do
      bonds := bonds ++ [⟨v,atoms.length,.single⟩]
      atoms := atoms ++ [.aliphatic .H]
  return {atoms,bonds}

/-- A nondegenerate local frame for the exocyclic C=C. Only the six
coordinates that enter its measurement are specified. -/
private def position : Geometry
  | 0 => some ⟨0,0,0⟩
  | 7 => some ⟨4,0,0⟩
  | 1 => some ⟨0,1,0⟩
  | 5 => some ⟨0,-1,0⟩
  | 8 => some ⟨4,1,0⟩
  | 23 => some ⟨4,-1,0⟩
  | _ => none

private def child? (t : CanonicalSourceTree) (id : Nat) := do
  let [u] := (RingAlkeneAuxiliary.children t).filter (fun u =>
    !(RingAlkeneAuxiliary.source u).forcedLeaf && (RingAlkeneAuxiliary.source u).atom == id) | none
  return u

private def halves (root : CanonicalSourceTree) (path : List Nat) := do
  let c ← path.foldlM (fun (c : Cursor) id => do return c.enter (← child? c.tree id)) ⟨root,none⟩
  let far ← child? c.tree 7
  return (RingAlkeneAuxiliary.cut c.tree far c.back,far)

private def cutAt (path : List Nat) := do
  let root ← RingAlkeneAuxiliary.coreTree? molecule 3 []
  halves root path

private def cutFrame? (path : List Nat) := do
  let (s,t) ← cutAt path
  let f ← RingAlkeneEdgeReversal.atomicFrame? molecule 3 s t
  return (f,(RingAlkeneAuxiliary.source s).atom,(RingAlkeneAuxiliary.source t).atom)

private def firstFrame : RingAlkeneAuxiliary.Frame := ⟨0,7,1,5,8,23⟩
private def secondFrame : RingAlkeneAuxiliary.Frame := ⟨0,7,5,1,8,23⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1500000 in
private theorem ranked_frames : cutFrame? [2,1,0] = some (firstFrame,0,7) ∧
    cutFrame? [4,5,0] = some (secondFrame,0,7) := by decide +kernel

/-- The observed geometric class, retaining missing coordinates and any active dependency. -/
def pathClass (path : List Nat) (entry fuel : Nat) (active : List (Nat × Nat)) (g : Geometry) := do
  let (s,t) ← cutAt path
  let some o ← RingAlkeneAuxiliary.observer molecule (fun f => f.measure g) 3 fuel active entry s t | none
  return o.geometry

open private RingAlkeneEdgeReversal.bond RingAlkeneEdgeReversal.atom RingAlkeneEdgeReversal.tiedArms? from TetraStereo.Engine.RingAlkeneEdgeReversal

private theorem from_frame (path : List Nat) (f : RingAlkeneAuxiliary.Frame)
    (ok : cutFrame? path = some (f,0,7)) (entry d : Nat) (active : List (Nat × Nat))
    (free : (0,7) ∉ active) (g : Geometry) :
    pathClass path entry (d+1) active g =
      (f.measure g).map (fun c => if c then .seqcis else .seqtrans) := by
  unfold cutFrame? at ok
  obtain ⟨⟨s,t⟩,cut,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨frame,hit,out⟩ := Option.bind_eq_some_iff.mp rest
  change some (frame,(RingAlkeneAuxiliary.source s).atom,(RingAlkeneAuxiliary.source t).atom) =
    some (f,0,7) at out
  obtain ⟨hf,ids⟩ := Prod.mk.inj (Option.some.inj out)
  obtain ⟨hs,ht⟩ := Prod.mk.inj ids
  subst f
  have allowed : RingAlkeneEdgeReversal.bond s t ∉ active := by
    simpa [RingAlkeneEdgeReversal.bond,RingAlkeneEdgeReversal.atom,hs,ht] using free
  unfold pathClass
  simp only [cut,Option.bind_eq_bind,Option.bind_some,
    RingAlkeneEdgeReversal.observer_of_atomicFrame molecule _ 3 d entry active s t frame hit allowed]
  cases frame.measure g <;> rfl

/-- For every geometry both visits are missing together or one is seqcis
and the other seqtrans. This holds at every positive fuel with the bond free. -/
theorem all_geometry (d : Nat) (active : List (Nat × Nat)) (free : (0,7) ∉ active) (g : Geometry) :
    (pathClass [2,1,0] 1 (d+1) active g,pathClass [4,5,0] 5 (d+1) active g) =
    ((firstFrame.measure g).map (fun c => if c then .seqcis else .seqtrans),
     (firstFrame.measure g).map (fun c => if c then .seqtrans else .seqcis)) := by
  rw [from_frame _ _ ranked_frames.1 _ _ _ free,from_frame _ _ ranked_frames.2 _ _ _ free]
  have swap : secondFrame.measure g = (firstFrame.measure g).map Bool.not :=
    RingMonoalkeneReport.Exocyclic.cis_rows g 0 7 1 5 8 23
  rw [swap]
  rcases firstFrame.measure g with _ | ⟨_ | _⟩ <;> rfl

/-- Read the same physical bond along a specified real occurrence path. -/
def visit (path : List Nat) (entry : Nat) (g : Geometry) := do
  let root ← RingAlkeneAuxiliary.coreTree? molecule 3 []
  let (near,far) ← halves root path
  let some o ← RingAlkeneAuxiliary.observer molecule (fun f => f.measure g) 3 2 [] entry near far | none
  return (o.unit,o.geometry)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1500000 in
theorem two_visits : visit [2,1,0] 1 position = some ((0,7),.seqcis) ∧
    visit [4,5,0] 5 position = some ((0,7),.seqtrans) := by decide +kernel

/-- No function of the physical bond alone reproduces these two visits. -/
theorem no_bond_label (label : Nat × Nat → OfficialRule3Geometry) :
    ¬ (∀ path entry u k, visit path entry position = some (u,k) → label u = k) := by
  intro all
  have a := all _ _ _ _ two_visits.1
  have b := all _ _ _ _ two_visits.2
  exact OfficialRule3Geometry.noConfusion (a.symm.trans b)

private def swapRingPositions : Geometry := fun i =>
  if i == 1 then position 5 else if i == 5 then position 1 else position i

private def checkVisit (root : CanonicalSourceTree) (path : List Nat) (entry : Nat)
    (expected : OfficialRule3Geometry) : IO Unit := do
  let some (near,far) := halves root path | throw (IO.userError "missing alkene cut")
  let read := fun (f : RingAlkeneAuxiliary.Frame) => f.measure position
  let edge := RingAlkeneAuxiliary.observer molecule read 3 2 []
  let mark := fun a b v k => some (some (⟨(0,7),a,b,some v,k⟩ : CanonicalRule3Observation))
  let forward := mark 0 7 entry expected
  let reverse := mark 7 0 8 expected
  unless edge entry near far == forward && edge 8 far near == reverse do
    throw (IO.userError s!"incorrect directed records on ring path {path}")
  for policy in [(fun _ _ _ _ => true : RingAlkeneEdgeReversal.Policy),
      (fun _ _ t u => (RingAlkeneAuxiliary.source t).atom < (RingAlkeneAuxiliary.source u).atom)] do
    let observed := RingAlkeneEdgeReversal.observe policy molecule read 3 2 []
    unless observed entry near far == forward && observed 8 far near == reverse do
      throw (IO.userError "evaluation direction changed an addressed observation")
  for failed in [RingAlkeneAuxiliary.observer molecule read 3 2 [(0,7)],
      RingAlkeneAuxiliary.observer molecule read 3 0 [],
      RingAlkeneAuxiliary.observer molecule (fun _ => none) 3 2 []] do
    unless (failed entry near far).isNone && (failed 8 far near).isNone do
      throw (IO.userError "a refused observation became available when reversed")
  IO.println s!"Path {path}: {repr expected} in both directions; evidence entries {entry} and 8."

/-- Move the traversal onto each physical visit to atom 7. Each rotated
input must recover the identical chemically rooted tree and both readings. -/
private def rotatedVisits (root : CanonicalSourceTree) : IO Unit := do
  for path in [[2,1,0,7],[4,5,0,7]] do
    let some (here : Cursor) := path.foldlM (fun (c : Cursor) id => do
      return c.enter (← child? c.tree id)) ⟨root,none⟩ | throw (IO.userError "missing rotation path")
    let moved := here.oriented
    unless (RingAlkeneAuxiliary.source moved).atom == 7 && moved != root do
      throw (IO.userError "expected a different traversal root")
    let some old := RingOccurrenceOrder.recover? molecule (molecule.atomCount+3) (canonicalCenterRoot 3) moved |
      throw (IO.userError "chemical root recovery failed")
    unless old == root do throw (IO.userError "physical order or occurrence records changed")
    checkVisit old [2,1,0] 1 .seqcis
    checkVisit old [4,5,0] 5 .seqtrans
    IO.println s!"Traversal 3::{path} recovers the exact original tree and both Rule 3 visits."

def replay : IO Unit := do
  let some root := RingAlkeneAuxiliary.coreTree? molecule 3 [] | throw (IO.userError "missing root")
  checkVisit root [2,1,0] 1 .seqcis
  checkVisit root [4,5,0] 5 .seqtrans
  rotatedVisits root
  let rank := RingAlkeneEdgeReversal.certainLigandRank? molecule
  for (g,senior,junior) in [(position,2,4),(swapRingPositions,4,2)] do
    let some (_,slots) := RingAlkeneEdgeReversal.tiedArms? molecule g 3 2 4 |
      throw (IO.userError "missing constitutionally tied ring arms")
    let missing := slots.map fun (_,s,t) => ((RingAlkeneAuxiliary.source s).atom,(RingAlkeneAuxiliary.source t).atom)
    unless missing == [(8,9),(8,9)] do
      throw (IO.userError s!"unexpected unresolved observations {missing}")
    unless rank g 3 2 4 == some ⟨senior,junior,some 4⟩ do
      throw (IO.userError s!"the complete ring-arm comparison did not give {senior} > {junior} at sphere 4")
    IO.println s!"At carbon 3, ligand {senior} precedes {junior} at sphere 4 for every completion."

end RingAlkeneReversalExample
assert_kernel_only RingAlkeneReversalExample.all_geometry
assert_kernel_only RingAlkeneReversalExample.no_bond_label
def main : IO Unit := RingAlkeneReversalExample.replay
