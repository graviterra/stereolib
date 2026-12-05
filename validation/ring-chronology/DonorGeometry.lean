import TetraStereo.Engine.RingDonorGeometry

/-! Exact coordinates on the dependent-hub ring panel, in Angstrom. -/
namespace DonorGeometryWitness
open TetraStereo.OneCenter TetraStereo.Engine RingDonorGeometry
open LocalizedGenericMarkedRecalculation (readback?)
open private RingDonorRoutes.donors? from TetraStereo.Engine.RingDonorRoutes

private structure Sample where
  seed : Nat
  points : List (List Int)
  deriving Lean.FromJson

private structure Panel where
  name : String
  carbons : Nat
  bonds : List (List Nat)
  samples : List Sample
  deriving Lean.FromJson

private def graph (g : Panel) (n : Nat) : RawMolecule where
  atoms := List.replicate g.carbons (.aliphatic .C) ++ List.replicate (n-g.carbons) (.aliphatic .H)
  bonds := g.bonds.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩

private def recenter? (m : RawMolecule) (cfg : SpatialConfiguration) : Option SpatialConfiguration := do
  let geom := fun i => cfg.positions[i]?
  let left ← donorFrame? m geom (m.writtenNeighbors 7)
  let right ← donorFrame? m geom (m.writtenNeighbors 8)
  return ⟨(cfg.positions.set 7 (centered left).center).set 8 (centered right).center⟩

def run : IO Unit := do
  let mut total := 0
  let mut stable := 0
  for line in (include_str "random-rings/alkene-auxiliaries/donor-panels.jsonl").splitOn "\n" do
    if line.isEmpty then continue
    let g ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Panel))
    if g.name != "dependent" then continue
    let some first := g.samples.head? | throw (IO.userError "empty panel")
    let m := graph g first.points.length
    unless (m.bonds.filter fun e => e.kind == .double).map (fun e => (e.source,e.target)) == [(0,1)]
      do throw (IO.userError "unexpected planar geometry dependency")
    let some (a,b,x,y) := RingDonorRoutes.donors? m (fun _ => none) 0 1 []
      | throw (IO.userError "failed to build donor branches")
    let compareHands := RingAlkeneDonors.compareHands? (m.atomCount+2) x y
    for s in g.samples do
      let original := s.points.map fun row =>
        CartesianPoint3.mk (((row[0]! : Int) : ℚ)/10000) (((row[1]! : Int) : ℚ)/10000) (((row[2]! : Int) : ℚ)/10000)
      for mirror in [false,true] do
        let cfg : SpatialConfiguration := ⟨if mirror then original.map CartesianPoint3.reflectX else original⟩
        let some repaired := recenter? m cfg | throw (IO.userError "missing centroid")
        let coord := fun i => cfg.positions[i]?
        let shifted := fun i => repaired.positions[i]?
        let some result := compareHands (readback? coord) | throw (IO.userError "missing exact comparison")
        let certified := compareHands (stableHand? m coord (1/10))
        unless certified.isNone || certified == some result do throw (IO.userError "unstable certificate")
        unless compareHands (stableHand? m shifted (1/10)) == some result do
          throw (IO.userError "moving hubs failed to preserve and certify the comparison")
        if s.seed == 89323 || s.seed == 89351 then
          let required : Int := if s.seed == 89323 then -1 else 1
          unless result.rule == some .lower && compare result.score 0 == compare required 0 &&
              RingDonorGeometry.fromGeometryStable? m cfg (1/10) 0 1 [] == none &&
              RingDonorGeometry.fromGeometryStable? m repaired (1/10) 0 1 [] ==
                some (.donors a b result) do throw (IO.userError s!"unexpected comparison {repr result}")
          IO.println s!"{s.seed} mirror={mirror}: Rule 4c {result.score}, original uncertified, centered certified"
        total := total+1
        if certified.isSome then stable := stable+1
  unless total == 128 do throw (IO.userError "incomplete replay")
  IO.println s!"{total} exact results preserved and certified after centering; {stable} originally certified"

end DonorGeometryWitness
def main : IO Unit := DonorGeometryWitness.run
