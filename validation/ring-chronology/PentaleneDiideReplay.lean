import FusedDianionMarginals
import IndenylVacancyReplay
import TetraStereo.Engine.PublicAPI

namespace PentaleneDiideReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine FusedVacancyWeights FusedDianionMarginals
open private arm? from IndenylVacancyReplay
open private pentaleneJunctions? from TetraStereo.Engine.RingMancudePositions

private abbrev Form := List Nat × List Edge

/-- Enumerate each unordered vacancy pair once, then each complete matching
of the remaining atoms in the eight-carbon component. -/
private def formsOn (edges : List Edge) : List (List Nat × List Edge) := Id.run do
  let sites := List.range 8
  return sites.flatMap fun a => (sites.filter (a < ·)).flatMap fun b =>
    (matchings (containsUndirectedEdge edges) 8 ((sites.erase a).erase b)).map ([a,b],·)

def diideForms := formsOn (graph 2 2)

def vacancyCounts := (List.range 8).map fun v => diideForms.countP fun f => f.1.contains v

theorem counts : diideForms.length = 20 ∧ vacancyCounts = [4,6,4,6,4,6,4,6] := by decide +kernel

/-- Each ring selects each of its five sites once. Four pairs admit a
matching and the remaining pair (2,6) realizes the sharp one-fifth loss. -/
def coupling : List Edge := [(0,7),(1,0),(2,6),(3,4),(4,5)]

theorem sharp_fifth :
    coupling.length = 5 ∧
    (∀ v ∈ [0,1,2,3,4], (coupling.map Prod.fst).count v = 1) ∧
    (∀ v ∈ [0,4,5,6,7], (coupling.map Prod.snd).count v = 1) ∧
    (coupling.filter fun (a,b) => !(diideForms.any fun (vs,_) => vs.contains a && vs.contains b)) =
      [(2,6)] := by decide +kernel

/-- Sweep every possible single chord of an eight-membered perimeter.
Only the four opposite pairs yield two fused pentagons. -/
theorem recognized_chords : ((List.range 8).flatMap fun a =>
    ((List.range 8).filter fun b => a+1 < b && !(a == 0 && b == 7) &&
      (pentaleneJunctions? (perimeter 8 ++ [(a,b)]) (List.range 8)).isSome).map (a,·)) =
    [(0,4),(1,5),(2,6),(3,7)] := by decide +kernel

private def molecule (left right : Form) (rev : Bool) (edges : List Edge := graph 2 2) : RawMolecule := Id.run do
  let ringAtoms (n attachment : Nat) (edges : List Edge) (f : Form) := (List.range n).map fun v =>
    if f.1.contains v then
      let degree := edges.countP fun (a,b) => a == v || b == v
      ({element := .C,charge := -1,explicitHydrogens? := some (3-degree-(if v == attachment then 1 else 0))} : AtomSpec)
    else .aliphatic .C
  let ringBonds (offset : Nat) (edges : List Edge) (f : Form) : List RawBond :=
    edges.map fun (a,b) => ⟨a+offset,b+offset,if containsUndirectedEdge f.2 a b then .double else .single⟩
  let atoms := ringAtoms 8 1 edges left ++ [.aliphatic .O,.aliphatic .C] ++
      ringAtoms 5 2 (perimeter 5) right
  let bonds : List RawBond := ringBonds 0 edges left ++ ringBonds 10 (perimeter 5) right ++
      [⟨1,9,.single⟩,⟨9,12,.single⟩,⟨9,8,.single⟩]
  let m : RawMolecule := {atoms,bonds := if rev then bonds.reverse.map (fun b => ⟨b.target,b.source,b.kind⟩) else bonds}
  return m.withExplicitHydrogens

private def drawing (h : Nat) (mirror : Bool) (i : Nat) : CartesianPoint3 :=
  let p : CartesianPoint3 := if i == 1 then ⟨-2,-1,0⟩ else if i == 12 then ⟨2,-1,0⟩
    else if i == 8 then ⟨1,1,1⟩ else if i == h then ⟨-1,1,-1⟩ else ⟨0,0,0⟩
  if mirror then p.reflectX else p

private def check (left right : Form) (rev : Bool) (freq : List Nat) (n : Nat) : IO Unit := do
  let m := molecule left right rev
  unless m.valenceOK? && m.stereochemicalAdmissible? do throw (IO.userError "invalid molecular input")
  let [h] := (((m.writtenNeighbors 9).erase 1).erase 12).erase 8 | throw (IO.userError "missing central H")
  let geometry (mirror : Bool) : SpatialConfiguration := ⟨(List.range m.atomCount).map (drawing h mirror)⟩
  unless ringPentalene1966Arms? m [9] 1 12 == some (.first 2 true) &&
      ringPentalene1966Tetrahedral? m (geometry false) 9 == some .S &&
      ringPentalene1966Tetrahedral? m (geometry true) 9 == some .R &&
      (ringMancudePositionTetrahedral? m (geometry false) 9).isNone do
    throw (IO.userError s!"public pentalene recognition {repr left.1}/{repr right.1}, {rev}")
  for additive in [true,false] do
    let z (v : Nat) : ℚ := if v ≥ 10 then label (1/5) else if additive then label (share 2 2 v)
      else label ((freq.getD v 0 : ℚ)/n)
    let some ts := (m.writtenNeighbors 9).mapM (fun a => do return (a,← arm? m z a))
      | throw (IO.userError "incomplete ligand rows")
    let some l := ts.lookup 1 | throw (IO.userError "missing dianion")
    let some r := ts.lookup 12 | throw (IO.userError "missing monoanion")
    let sorted := ts.mergeSort fun x y => (RingRationalLigand.compareTable x.2 y.2).isGE
    let order := sorted.map Prod.fst
    unless (l.getD 1 []).map Prod.snd == [6,6,if additive then 24/5 else 21/5] &&
        (r.getD 1 []).map Prod.snd == [6,6,24/5] &&
        RingAlkeneSphereAudit.scan l r == (if additive then .first 2 true else .first 1 false) &&
        (sorted.zip sorted.tail).all (fun (x,y) => RingRationalLigand.compareTable x.2 y.2 == .gt) &&
        order == (if additive then [8,1,12,h] else [8,12,1,h]) &&
        RingDonorGeometry.stableHand? m (fun i => some (drawing h false i)) 0 order == some (if additive then .S else .R) &&
        RingDonorGeometry.stableHand? m (fun i => some (drawing h true i)) 0 order == some (if additive then .R else .S) do
      throw (IO.userError s!"{repr left.1}/{repr right.1}, additive {additive}: {repr (RingAlkeneSphereAudit.scan l r)} {repr order}")

#eval show IO Unit from do
  let mono := (census (perimeter 5) 5).zipIdx.flatMap fun (ds,v) => ds.map ([v],·)
  let freq := vacancyCounts
  let ds := diideForms
  for l in ds do
    for r in mono do
      for rev in [false,true] do check l r rev freq ds.length
  for chord in [2,3] do
    let edges := perimeter 8 ++ [(0,chord)]
    let m := molecule (formsOn edges).head! mono.head! false edges
    unless m.valenceOK? && m.stereochemicalAdmissible? &&
        (ringPentalene1966Arms? m [9] 1 12).isNone do
      throw (IO.userError s!"admitted nonpentalene chord {chord}")
  IO.println s!"{ds.length} pentalene diide × {mono.length} cyclopentadienide drawings in both bond orders. Additive shares: S, mirror R at III. Whole-form weights: R, mirror S at II."

end PentaleneDiideReplay
assert_kernel_only PentaleneDiideReplay.counts
assert_kernel_only PentaleneDiideReplay.sharp_fifth
assert_kernel_only PentaleneDiideReplay.recognized_chords
