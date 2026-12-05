import TetraStereo.Engine.RingDonorCentroid

namespace RingCentroidExample
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary
open RingDonorCentroid RingCoreDirection RawMolecule
open private RingAlkeneAuxiliary.component? RingAlkeneAuxiliary.remoteDistance RingAlkeneAuxiliary.coreTree? RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children from TetraStereo.Engine.RingAlkeneAuxiliary

/-- 1,1-Bis(3-methylcyclobutyl)prop-1-ene, with all hydrogens explicit. -/
def molecule : RawMolecule := Id.run do
  let ring := fun (a : Nat) => [(0,a),(a,a+1),(a+1,a+2),(a+2,a+3),(a+3,a),(a+2,a+4)]
  let singles := [(1,2)] ++ ring 3 ++ ring 8
  let heavy : List RawBond := [⟨0,1,.double⟩] ++ singles.map fun (a,b) => ⟨a,b,.single⟩
  let mut atoms := List.replicate 13 (.aliphatic .C)
  let mut bonds := heavy
  for (hydrogens,carbon) in [0,1,3,1,2,1,2,3,1,2,1,2,3].zipIdx do
    for _ in List.range hydrogens do
      bonds := bonds ++ [⟨carbon,atoms.length,.single⟩]
      atoms := atoms ++ [.aliphatic .H]
  return {atoms,bonds}

def fresh := do
  let a ← RingMonoalkeneReport.key? molecule 5 4
  let b ← RingMonoalkeneReport.key? molecule 5 6
  return RawMolecule.compareCanonicalBranchKeys a b

def auxiliary (via : Nat) (once : RingCoreCopies.Edges) :=
  coreRayComparison? molecule 0 [3,via,5] 4 6 [(0,1)] once

private structure Reading where
  location : CanonicalBranchNode
  head : CanonicalBranchNode
  one : List (List CanonicalAtomicEntry)
  origins : List (List CanonicalNatEntry)
  mass : List (List CanonicalNatEntry)
  deriving DecidableEq

/-- Read every directed incidence. Compare exact addressed layers and
construction records, keeping multiplicities when ring paths rejoin. -/
private def readings : Nat → Cursor → Option (List Reading)
  | 0,_ => none
  | d+1,c => do
    let here ← c.sides.mapM fun s => do
      let k ← RingAlkeneAuxiliary.component? molecule RingAlkeneAuxiliary.remoteDistance
        (fun _ _ _ => some none) (2*molecule.atomCount+3) 1 c.tree s none
      return ⟨RingAlkeneAuxiliary.source c.tree,RingAlkeneAuxiliary.source s,
        k.constitutional.rule1a,k.constitutional.rule1b,k.constitutional.rule2⟩
    let below ← (RingAlkeneAuxiliary.children c.tree).mapM fun t => readings d (c.enter t)
    return here ++ below.flatten

def replay : IO Unit := do
  unless fresh == some .eq do throw (IO.userError "fresh ring paths at atom 5 should tie")
  for once in [[],[(0,1)]] do
    unless auxiliary 4 once == some .gt && auxiliary 6 once == some .lt do
      throw (IO.userError "auxiliary priority should reverse between visits")
  IO.println "Atom 5 fresh: tie. Alkene visits: 4 > 6 and 6 > 4 under both copy policies."
  for start in [0,1,2,3,5,7] do
    let edges := [(0,1)]
    let some tree := RingAlkeneAuxiliary.coreTree? molecule start [] | throw (IO.userError "missing occurrence tree")
    for once in [[],edges] do
      let view := RingCoreCopies.project (RingCoreCopies.joins edges) (RingCoreCopies.joins once) tree
      let center := (centroid view).val
      let fuel := (2*molecule.atomCount+3)
      let some before := readings fuel ⟨view,none⟩ | throw (IO.userError "missing original reading")
      let some after := readings fuel ⟨center.oriented,none⟩ | throw (IO.userError "missing centroid reading")
      unless before.length == 2*(nodes view - 1) && decide (before.Perm after) do
        throw (IO.userError s!"changed constitutional key for root {start}, projection {once}")
      if start == 0 then
        unless lightEntry view 3 && lightEntry view 8 do throw (IO.userError "missing alkene-arm bound")
      if start == 2 then
        unless (RingAlkeneAuxiliary.source center.tree).atom != start do throw (IO.userError "expected a nontrivial reroot")
      IO.println s!"root {start}, count-once {once.length}, centroid atom {(RingAlkeneAuxiliary.source center.tree).atom}, {before.length} directed keys preserved"

end RingCentroidExample

def main := RingCentroidExample.replay
