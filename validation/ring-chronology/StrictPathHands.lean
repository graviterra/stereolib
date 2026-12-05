import TetraStereo.Engine.RingStrictPathHand
import Lean.Data.Json

/-! End-to-end tests of auxiliary hands in monofluorocycloalkanes and of
a central tetrahedron bearing two independent enantiomorphic ligand pairs.
Coordinates on the moment curve supply exact nonzero rational determinants. -/
namespace StrictPathHands
open TetraStereo.OneCenter TetraStereo.Engine
open RingAuxiliaryClosureChoice (RootHand Metric)
open RingAlkeneDonors (Ray)
open RingStrictPathHand (carriers carrierOrders?)
open LocalizedGenericMarkedRecalculation (readback?)

private def graph (elements : List Element) (edges : List (Nat × Nat)) : RawMolecule :=
  { atoms := elements.map AtomSpec.aliphatic, bonds := edges.map fun (a,b) => ⟨a,b,.single⟩ }

private def fluoroRing (n : Nat) : RawMolecule :=
  let cycle := (List.range n).map fun i => (i,(i+1)%n)
  let hydrogens := (List.range' 1 (n-1)).flatMap fun i => [(i,n+2*i),(i,n+2*i+1)]
  graph (List.replicate n .C ++ [.F] ++ List.replicate (2*n-1) .H)
    (cycle ++ [(0,n),(0,n+1)] ++ hydrogens)

private def coordinates (n : Nat) (swaps : List (Nat × Nat) := []) (mask : Nat := 0) : SpatialConfiguration :=
  ⟨(List.range n).map fun i =>
    let t : ℚ := swaps.zipIdx.foldl (fun j ((a,b),k) =>
      if !mask.testBit k then j else if j == a then b else if j == b then a else j) i
    ⟨t,t*t,t*t*t⟩⟩

private def chiral (h : RS) : Option RingNestedActivePair.Labels := some (.chiral h,.chiral h.swap)

private def squareRows (incoming outgoing : Nat) : List Ray :=
  [⟨incoming,2,some 0⟩,⟨outgoing,1,some 1⟩,⟨4,3,some 2⟩,⟨5,0,some 3⟩]

private theorem square_leg (p : List Nat) (a b : Nat) (metric : Metric)
    (facts : RingRawForkExchange.rawRanks? (fluoroRing 4) 2 p metric = some (squareRows a b))
    (g : SpatialConfiguration) (mode : RootHand) :
    RingRecursiveDonors.fromRaw? (fluoroRing 4) g 2 p metric mode =
      (readback? (fun i => g.positions[i]?) [4,a,b,5]).map chiral := by
  have bonds : (fluoroRing 4).bonds.all (·.kind == ParsedBondKind.single) = true := by decide +kernel
  rw [RingStrictPathHand.strict_path_hand (by decide +kernel) (fun b hb => beq_iff_eq.mp
    (List.all_eq_true.mp bonds b hb)) facts (by change [2,1,3,0].Nodup; decide)]
  unfold carriers RingStereoSiblingPass.order
  rw [← CentresRing.replayListSort_eq]
  rfl'

/-- One physical carbon, two visits from the opposite carbon and a fresh
primary query, for every coordinate assignment and either root-hand policy. -/
theorem square (g : SpatialConfiguration) (metric : Metric) (mode : RootHand) :
    RingRecursiveDonors.fromRaw? (fluoroRing 4) g 0 [] metric mode = some none ∧
    RingRecursiveDonors.fromRaw? (fluoroRing 4) g 2 [1,0] metric mode =
      (readback? (fun i => g.positions[i]?) [4,1,3,5]).map chiral ∧
    RingRecursiveDonors.fromRaw? (fluoroRing 4) g 2 [3,0] metric mode =
      ((readback? (fun i => g.positions[i]?) [4,1,3,5]).map RS.swap).map chiral := by
  constructor
  · apply RingRecursiveDonors.fromHands_extends _ _ _ _ _ (f := fun _ => none) (fun _ _ h => by contradiction)
    cases metric <;> cases mode <;> decide +kernel
  · constructor
    · apply square_leg
      cases metric <;> decide +kernel
    · rw [← LocalizedMarkedTerminalGaugeSwap.readback_swap23]
      apply square_leg
      cases metric <;> decide +kernel

/-- Two CHFCl and two oxiran-2-yl ligands, each with an independently
invertible attachment tetrahedron. The central carbon is vertex zero. -/
private def pairedArms (onePair : Bool) := graph
  ([.C,.C,.Cl,.F,.H,.C,(if onePair then .Br else .Cl),.F,.H] ++
    List.flatten (List.replicate 2 [.C,.O,.C,.H,.H,.H]))
  (([1,5] : List Nat).flatMap (fun a => [(0,a),(a,a+1),(a,a+2),(a,a+3)]) ++
    ([9,15] : List Nat).flatMap (fun a =>
      [(0,a),(a,a+1),(a+1,a+2),(a+2,a),(a,a+3),(a+2,a+4),(a+2,a+5)]))

private def auditPairs (onePair : Bool) : IO Unit := do
  let m := pairedArms onePair
  let mut assigned := 0
  let mut ties := 0
  for mask in List.range 16 do
    let normal := coordinates m.atomCount [(2,3),(6,7),(10,12),(16,18)] mask
    for g in [normal,⟨normal.positions.map CartesianPoint3.reflectX⟩] do
      let read := readback? (fun i => g.positions[i]?)
      let some a := read [2,3,0,4] | throw (IO.userError "missing first CHFCl hand")
      let some b := read [6,7,0,8] | throw (IO.userError "missing second CHFCl hand")
      let some c := read [10,11,0,12] | throw (IO.userError "missing first oxiran-2-yl hand")
      let some d := read [16,17,0,18] | throw (IO.userError "missing second oxiran-2-yl hand")
      let front := (if onePair then [5,1] else if a == .R then [1,5] else [5,1])
      let rear := (if c == .R then [9,15] else [15,9])
      for metric in [Metric.construction,.auxiliary] do
        for mode in [RootHand.withheld,.measured] do
          let orders := carrierOrders? m g 0 [] metric mode
          let result := RingRecursiveDonors.fromRaw? m g 0 [] metric mode
          if (!onePair && a == b) || c == d then
            unless orders == some (none,none) && result == some none do
              throw (IO.userError s!"mask {mask}: expected a tied pair, got {repr orders} {repr result}")
            ties := ties+1
          else
            let forward := front ++ rear
            let reflected := (if onePair then front else front.reverse) ++ rear.reverse
            let expected := (read forward).map fun h => if onePair then
              some (.pseudoasymmetric (pseudoRSOfRS h),.pseudoasymmetric (pseudoRSOfRS h)) else chiral h
            unless orders == some (some forward,some reflected) && result == expected do
              throw (IO.userError s!"mask {mask}: expected {forward}, {reflected}; got {repr orders} {repr result}")
            assigned := assigned+1
  if onePair then
    IO.println s!"Br/Cl control: {assigned} lowercase readings with one exchange, {ties} tied readings"
  else
    IO.println s!"Two ligand pairs: {assigned} uppercase readings with two exchanges, {ties} tied readings"

private def auditCycles : IO Unit := do
  let mut visits := 0
  let mut primary := 0
  for n in List.range' 3 8 do
    let m := fluoroRing n
    let g := coordinates m.atomCount
    for metric in [Metric.construction,.auxiliary] do
      for mode in [RootHand.withheld,.measured] do
        unless RingRecursiveDonors.fromRaw? m g 0 [] metric mode == some none do
          throw (IO.userError s!"primary assignment for size {n}")
        primary := primary+1
        for root in List.range' 1 (n-1) do
          for (path,order) in [((List.range root).reverse,[n,1,n-1,n+1]),
              (List.range' (root+1) (n-root-1) ++ [0],[n,n-1,1,n+1])] do
            let ranks := RingRawForkExchange.rawRanks? m root path metric
            let read := readback? (fun i => g.positions[i]?) order
            unless read.isSome && (ranks.map carriers == some order) &&
                (RingRecursiveDonors.fromRaw? m g root path metric mode == read.map chiral) do
              throw (IO.userError s!"size {n}, root {root}, path {path}, ranks {repr ranks}")
            visits := visits+1
  IO.println s!"Fluorocycloalkanes of sizes 3 through 10: {visits} strict auxiliary readings and {primary} primary ties"

def run : IO Unit := do
  auditCycles
  auditPairs false
  auditPairs true

/-- Exact central predictions for the pinned Jmol 3D replay. An extra
coordinate exchange inverts the measurement at the central carbon. -/
def exportModels : IO Unit := do
  for key in List.range 128 do
    let m := pairedArms (key.testBit 6)
    let swaps := [(2,3),(6,7),(10,12),(16,18),(1,5)]
    let normal := coordinates m.atomCount swaps key
    let g : SpatialConfiguration := if key.testBit 5 then ⟨normal.positions.map CartesianPoint3.reflectX⟩ else normal
    let some result := RingRecursiveDonors.fromRaw? m g 0 [] .auxiliary .withheld |
      throw (IO.userError s!"missing descriptor reading for model {key}")
    let letter := match result with
      | some (.chiral .R,_) => "R" | some (.chiral .S,_) => "S"
      | some (.pseudoasymmetric .r,_) => "r" | some (.pseudoasymmetric .s,_) => "s"
      | none => ""
    let atoms := m.atoms.map fun a => match a.element with
      | .C => "C" | .H => "H" | .O => "O" | .F => "F" | .Cl => "Cl" | .Br => "Br" | _ => "?"
    IO.println (Lean.Json.mkObj [("key",Lean.toJson key),("atoms",Lean.toJson atoms),
      ("bonds",Lean.toJson (m.bonds.map fun b => [b.source,b.target])),
      ("points16",Lean.toJson (g.positions.map fun p => [(16*p.x).num,(16*p.y).num,(16*p.z).num])),
      ("expected",Lean.toJson letter),("rule",Lean.toJson (if result.isSome then "5" else "tie"))]).compress

end StrictPathHands
assert_kernel_only StrictPathHands.square
def main (args : List String) : IO Unit :=
  if args == ["--export"] then StrictPathHands.exportModels else StrictPathHands.run
