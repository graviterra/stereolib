import Rule1bStagedAssignments

namespace Rule1bReconstructedRoots
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open TetraStereo.Examples.BlueBookRingDuplicate (molecule isotopeControl geometry hydrogenParents)
open RingAuxiliaryClosureChoice (Metric keysAt?)
open private coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open private realPaths from Rule1bFocusInference
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- First deciding constitutional rule and the hand of the actual C-1 frame. -/
structure Reading where
  rule : CanonicalRuleStage
  hand : RS
  deriving BEq, DecidableEq, Repr

def readAt? (m : RawMolecule) (r : Nat) (v : CanonicalSourceTree) (path : List Nat)
    (metric : Metric) : Option Reading := do
  let c ← RingTwoSidedDonors.follow? path ⟨v,none⟩
  guard ((r::path).getLast? == some 1)
  let keys ← keysAt? m r path metric v c
  let o ← keys.lookup 0
  let a ← keys.lookup 2
  let b ← keys.lookup 10
  let h ← keys.lookup 26
  guard ([a,b].all fun k => compareCanonicalBranchKeys? o k == some .gt &&
    compareCanonicalBranchKeys? k h == some .gt)
  let ord ← compareCanonicalBranchKeys? a b
  let atoms ← match ord with
    | .gt => some [0,2,10,26] | .lt => some [0,10,2,26] | .eq => none
  let first := if compareSparseCanonicalLayers compareCIPAtomicLabel a.rule1a b.rule1a != .eq then CanonicalRuleStage.rule1a
    else if compareSparseCanonicalLayers compareRule1bRootDistance a.rule1b b.rule1b != .eq then CanonicalRuleStage.rule1b else CanonicalRuleStage.rule2
  return ⟨first, ← LocalizedGenericMarkedRecalculation.readback? geometry atoms⟩

def rows? (m : RawMolecule) (r : Nat) (v : CanonicalSourceTree) : Option (List (List Nat × Reading × Reading)) := do
  let ps := (realPaths (m.atomCount+3) v).filter (fun (p : List Nat) => p.getLast? == some 1)
  ps.mapM fun (p : List Nat) => do
    return (p, ← readAt? m r v p.tail .construction, ← readAt? m r v p.tail .auxiliary)

def rawRows? (m : RawMolecule) (r : Nat) := do
  rows? m r (← coreTree? m r [])

/-- A hydrogen falls in the same class as its parent in this fully written graph. -/
def expected (r : Nat) : Reading × Reading :=
  let a := if r < 26 then r else hydrogenParents[r-26]?.getD r
  if 3 ≤ a && a ≤ 9 then (⟨.rule1a,.R⟩,⟨.rule1a,.R⟩)
  else if [14,15,19,20,24,25].contains a then (⟨.rule1a,.S⟩,⟨.rule1a,.S⟩)
  else if [11,12,13,16,17,18,21,22,23].contains a then (⟨.rule1b,.R⟩,⟨.rule1b,.S⟩)
  else (⟨.rule1b,.S⟩,⟨.rule1b,.S⟩)

/-- Reconstruct from every atom, and compare the actual path *multiset* with
the reversed paths in the kernel-checked C-1 inventory. -/
private def replay (m : RawMolecule) (label : String) : IO Unit := do
  let mut total := 0
  let mut roots := [0,0,0,0]
  let mut classes := [0,0,0,0]
  for r in List.range m.atomCount do
    let some rows := rawRows? m r | throw (IO.userError s!"failed root {r}")
    let paths := ((Rule1bStagedReport.addresses.map (fun p => (1::p).reverse)).filter
      fun p => p.head? == some r)
    unless (rows.map Prod.fst).Perm paths && !rows.isEmpty && rows.all (fun x => x.2 == expected r) do
      throw (IO.userError s!"{label}: path or ranking mismatch at {r}: {repr rows}")
    let (a,b) := expected r
    let group := if a.rule == .rule1a then (if a.hand == .R then 0 else 1)
      else if a.hand != b.hand then 2 else 3
    roots := roots.modify group (· + 1)
    classes := classes.modify group (· + rows.length)
    total := total + rows.length
  unless total == 126 && roots == [20,18,24,6] && classes == [60,36,24,6] do throw (IO.userError "unexpected class counts")
  IO.println s!"{label}: {m.atomCount} construction roots, {total} C-1 occurrences. Rule 1a R/R={classes[0]!}, S/S={classes[1]!}; Rule 1b R/S={classes[2]!}, S/S={classes[3]!}."

#eval replay molecule "P-92.2.2 example 1"
#eval replay isotopeControl "C-10 carbon-13, C-2 carbon-12"

end Rule1bReconstructedRoots
