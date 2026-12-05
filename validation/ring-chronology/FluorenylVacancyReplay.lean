import RetainedRingMatchings
import IndenylVacancyReplay
import TetraStereo.Engine.PublicAPI

/-! Mixed fluorenylide/cyclopentadienide carbinol. All multiple bonds
belong to one of the two carbon ligands. -/
namespace FluorenylVacancyReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine FusedVacancyWeights RetainedRingMatchings
open private arm? drawing from IndenylVacancyReplay

/-- Reuse the preceding wedge coordinates: 9 is the center, 1 and 12
are the ring attachments, and 19 is O. -/
private def leftSites := [1,0,2,3,4,5,6,7,8,10,11,13,14]
private def rightSites := [12,15,16,17,18]

private abbrev Form := Nat × List Edge

private def raw (l r : Form) (rev : Bool) : RawMolecule := Id.run do
  let carbon (i : Nat) (sites : List Nat) (edges : List Edge) (f : Form) : AtomSpec :=
    if i == sites[f.1]! then
      let degree := edges.countP fun (a,b) => a == f.1 || b == f.1
      {element := .C,charge := -1,explicitHydrogens? := some (3 - (degree + (if f.1 == 0 then 1 else 0)))}
    else .aliphatic .C
  let atoms := (List.range 20).map fun i =>
    if i == 19 then .aliphatic .O else if leftSites.contains i then carbon i leftSites fluorenyl l
    else carbon i rightSites (perimeter 5) r
  let ring (sites : List Nat) (edges : List Edge) (f : Form) : List RawBond :=
    edges.map fun (x,y) => ⟨sites[x]!,sites[y]!,if containsUndirectedEdge f.2 x y then .double else .single⟩
  let bs : List RawBond := ring leftSites fluorenyl l ++ ring rightSites (perimeter 5) r ++
    [⟨1,9,.single⟩,⟨9,12,.single⟩,⟨9,19,.single⟩]
  let m : RawMolecule := {atoms,bonds := if rev then bs.reverse.map (fun b => ⟨b.target,b.source,b.kind⟩) else bs}
  return m.withExplicitHydrogens

private def check (l r : Form) (rev : Bool) (counts : List Nat) : IO Unit := do
  let m := raw l r rev
  unless m.stereochemicalAdmissible? && m.valenceOK? && m.localizedMancudeEdges.length == 20 do
    throw (IO.userError s!"invalid molecule {l.1} {r.1} {m.localizedMancudeEdges.length}")
  let [h] := (((m.writtenNeighbors 9).erase 1).erase 12).erase 19 | throw (IO.userError "missing H")
  let adj := containsUndirectedEdge m.localizedMancudeEdges
  let blocks := benzenePair.map (fun b => b.map fun i => leftSites[i]!)
  let retained := ringRetainedVacancySites adj leftSites blocks
  let cyclo := ringRetainedVacancySites adj rightSites []
  unless retained == [1] && cyclo == rightSites do throw (IO.userError "vacancy sites from written bonds")
  for keep in [true,false] do
    let z (v : Nat) : ℚ := if rightSites.contains v then label (1/(cyclo.length : ℚ)) else
      let i := leftSites.idxOf v
      if keep then label (if retained.contains v then 1/(retained.length : ℚ) else 0)
      else label ((counts.getD i 0 : ℚ)/counts.sum)
    unless z 1 == (if keep then 0 else 54/11) && z 12 == 24/5 do throw (IO.userError "unexpected labels")
    let some ts := (m.writtenNeighbors 9).mapM (fun a => do return (a,← arm? m z a))
      | throw (IO.userError "incomplete ligand table")
    let some a := ts.lookup 1 | throw (IO.userError "no fluorenylide")
    let some b := ts.lookup 12 | throw (IO.userError "no cyclopentadienide")
    let sorted := ts.mergeSort fun x y => (RingRationalLigand.compareTable x.2 y.2).isGE
    let order := sorted.map Prod.fst
    unless RingAlkeneSphereAudit.scan a b == .first 1 (!keep) &&
        (sorted.zip sorted.tail).all (fun (x,y) => RingRationalLigand.compareTable x.2 y.2 == .gt) &&
        order == (if keep then [19,12,1,h] else [19,1,12,h]) &&
        RingDonorGeometry.stableHand? m (drawing m h false) 0 order == some (if keep then .R else .S) &&
        RingDonorGeometry.stableHand? m (drawing m h true) 0 order == some (if keep then .S else .R) do
      throw (IO.userError s!"drawing {l.1} {r.1} retention {keep}: {repr (RingAlkeneSphereAudit.scan a b)} {repr order} {z 1} {z 12}")

#eval show IO Unit from do
  let forms (cs : List (List (List Edge))) := cs.zipIdx.flatMap fun (ds,v) => ds.map (v,·)
  let cs := census fluorenyl 13
  let ls := forms cs
  let rs := forms (census (perimeter 5) 5)
  for l in ls do
    for r in rs do
      for rev in [false,true] do check l r rev (cs.map List.length)
  IO.println s!"{ls.length} fluorenylide × {rs.length} cyclopentadienide drawings, both bond orders. At sphere II, benzenoid retention gives R (mirror S); whole-form weights give S (mirror R)."

end FluorenylVacancyReplay
