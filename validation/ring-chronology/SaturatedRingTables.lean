import TetraStereo.Engine.RingValenceRankTotal

/-! Audit every carbon-rooted simple carbon path in the connected cyclic carbon
skeletons through four vertices. Complete each carbon to four single bonds
with explicit hydrogen atoms. -/
namespace SaturatedRingTables
open TetraStereo.OneCenter TetraStereo.Engine
open private RingAlkeneAuxiliary.source RingAlkeneAuxiliary.coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary

private abbrev Edges := List (Nat × Nat)

private def hydrogenated (n : Nat) (edges : Edges) : RawMolecule := Id.run do
  let mut count := n
  let mut bonds := edges
  for a in List.range n do
    let hydrogens := 4 - edges.countP (fun (u,v) => u == a || v == a)
    bonds := bonds ++ (List.range hydrogens).map fun i => (a,count+i)
    count := count + hydrogens
  return { atoms := (List.replicate n Element.C ++ List.replicate (count-n) Element.H).map AtomSpec.aliphatic
           bonds := bonds.map fun (a,b) => ⟨a,b,.single⟩ }

/-- Independent graph traversal lists the real carbon paths expected in the
occurrence tree. The empty extension checks the current carbon. -/
private def paths (edges : Edges) (seen : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 =>
    let here := seen.head!
    [] :: edges.flatMap fun (u,v) =>
      let next := if u == here then some v else if v == here then some u else none
      match next with
      | some a => if seen.contains a then [] else (paths edges (a::seen) k).map (a :: ·)
      | none => []

private def audit (name : String) (n : Nat) (edges : Edges) : IO Unit := do
  let m := hydrogenated n edges
  unless RingAlkeneConfiguration.supported m do throw (IO.userError s!"{name}: input admission failed")
  let mut tables := 0
  for root in List.range n do
    let some view := RingAlkeneAuxiliary.coreTree? m root [] | throw (IO.userError s!"{name}: root {root}")
    for path in paths edges [root] (n-1) do
      let some c := RingTwoSidedDonors.follow? path ⟨view,none⟩ | throw (IO.userError s!"{name}: path {root} {path}")
      unless (RingAlkeneAuxiliary.source c.tree).history.reverse == root :: path do
        throw (IO.userError s!"{name}: wrong occurrence for {root} {path}")
      for metric in [RingAuxiliaryClosureChoice.Metric.construction,.auxiliary] do
        let some ks := RingAuxiliaryClosureChoice.keysAt? m root path metric view c |
          throw (IO.userError s!"{name}: missing keys for {root} {path} {repr metric}")
        unless ks.length == 4 do throw (IO.userError s!"{name}: wrong key count")
        let direct := RingRawForkExchange.rawRanks? m root path metric
        unless direct == RingAuxiliaryClosureChoice.ranks? ks do
          throw (IO.userError s!"{name}: raw reader disagrees at {root} {path} {repr metric}")
        unless (direct.map List.length) == some 4 do
          throw (IO.userError s!"{name}: incomplete rank table at {root} {path} {repr metric}")
        tables := tables+1
  IO.println s!"{name}: {tables} four-key tables, all raw rank calls succeeded"

def run : IO Unit := do
  let triangle : Edges := [(0,1),(1,2),(2,0)]
  audit "cyclopropane" 3 triangle
  audit "methylcyclopropane" 4 (triangle ++ [(0,3)])
  audit "cyclobutane" 4 [(0,1),(1,2),(2,3),(3,0)]
  audit "bicyclobutane" 4 (triangle ++ [(1,3),(2,3)])
  audit "tetrahedrane" 4 (triangle ++ [(0,3),(1,3),(2,3)])

end SaturatedRingTables

def main : IO Unit := SaturatedRingTables.run
