import EndocyclicVacancyThreshold
import RingRawAuditReplay
import TetraStereo.Engine.PublicAPI

namespace EndocyclicVacancyReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingEndocyclicClosure
open private Fixture Fixture.name decode from RingRawAuditReplay

/-- The large ring has C0=C1, with B(OH)₂ at C1. From C0 a chain of
r−2 methylenes ends in an n-carbon monoanion, exactly level with C1
on the other arm. v chooses the vacancy in that second ring. -/
private def molecule (r n v : Nat) (reverseBonds : Bool) : RawMolecule := Id.run do
  let root := 2*r-2
  let boron := root+n
  let carbon := AtomSpec.aliphatic .C
  let anion := (List.range n).map fun i =>
    if i == v then {carbon with charge := -1,explicitHydrogens? := some (if i == 0 then 0 else 1)}
    else carbon
  let atoms := List.replicate root carbon ++ anion ++ [.aliphatic .B,.aliphatic .O,.aliphatic .O]
  let ring := (List.range r).map fun i => (⟨i,(i+1)%r,if i == 0 then .double else .single⟩ : RawBond)
  let chain := (List.range (r-2)).map fun i => (⟨r+i,r+i+1,.single⟩ : RawBond)
  let pendant := (List.range n).map fun i => (⟨root+i,root+(i+1)%n,
    if ((i+n-v)%n)%2 == 1 then .double else .single⟩ : RawBond)
  let edges := ring ++ [⟨0,r,.single⟩] ++ chain ++ pendant ++
    [⟨1,boron,.single⟩,⟨boron,boron+1,.single⟩,⟨boron,boron+2,.single⟩]
  let bonds := if reverseBonds then edges.reverse.map (fun b => ⟨b.target,b.source,b.kind⟩) else edges
  return ({atoms,bonds} : RawMolecule).withExplicitHydrogens

private def verify (r n v : Nat) (rev : Bool) : IO Unit := do
  let m := molecule r n v rev
  unless m.valenceOK? && m.stereochemicalAdmissible? do throw (IO.userError "invalid molecule")
  let fresh := ringMancude1966Arms? m [0] (r-1) r
  let entered := ringMancude1966Arms? m [1,0] (r-1) r
  unless fresh == some (.first (r-1) (n < 6)) && entered == some (.first (r-1) false) do
    throw (IO.userError s!"first difference r={r} n={n} v={v}: {repr fresh}, {repr entered}")
  if !rev then
    let some ring := EndocyclicVacancyThreshold.rows m [0] (r-1) | throw (IO.userError "ring rows")
    let some side := EndocyclicVacancyThreshold.rows m [0] r | throw (IO.userError "pendant rows")
    let some cut := EndocyclicVacancyThreshold.rows m [1,0] (r-1) | throw (IO.userError "cut rows")
    let some [(p,x),(q,y),(s,z)] := ring[r-1]? | throw (IO.userError "return row shape")
    unless (x,y,z) == (6,6,5) && ring.take (r-1) == side.take (r-1) && cut == ring.take (r-1) &&
        EndocyclicVacancyThreshold.rows m [1,0] r == some side &&
        side[r-1]? == some (EndocyclicVacancyThreshold.returnRow (p,q,s)
          (canonicalLabelValue (RingMancudePositions.oddLabel n))) do throw (IO.userError "molecular frontier")
  let boron := 2*r-2+n
  for cis in [true,false] do
    let side : ℚ := if cis then 1 else -1
    let g : SpatialConfiguration := ⟨(List.range m.atomCount).map (fun i =>
      if i == 0 then ⟨0,0,0⟩ else if i == 1 then ⟨2,0,0⟩
      else if i == r-1 then ⟨-1,1,0⟩ else if i == r then ⟨-1,-1,0⟩
      else if i == 2 then ⟨3,side,0⟩ else if i == boron then ⟨3,-side,0⟩ else ⟨0,0,0⟩)⟩
    let f := descriptor cis (n < 6) true
    let e := descriptor cis false true
    let expected : Alternatives := ⟨f,e,f,e⟩
    unless ringMancude1966AlkeneReadings? m g 0 1 == some expected do
      throw (IO.userError s!"return descriptors r={r} n={n} v={v} cis={cis}")
    if v == 0 && !rev then
      unless ringMancude1966RootInvariantAlkene? m g 1 0 == (if n < 6 then none else some e) do
        throw (IO.userError "root-invariant descriptor")

/-- independent review's control switches priorities at both ends. The two symmetric
readings cancel both switches, while the mixed readings each see one. -/
private def dipentyl : IO Unit := do
  let ring := (List.range 6).map fun i => (⟨i,(i+1)%6,if i == 0 then .double else .single⟩ : RawBond)
  let pentyl (endAtom start : Nat) := (List.range 5).map fun i =>
    (⟨if i == 0 then endAtom else start+i-1,start+i,.single⟩ : RawBond)
  let m := ({atoms := List.replicate 16 (.aliphatic .C), bonds := ring ++ pentyl 0 6 ++ pentyl 1 11}
    : RawMolecule).withExplicitHydrogens
  let g : SpatialConfiguration := ⟨(List.range m.atomCount).map (fun i =>
    if i == 0 then ⟨0,0,0⟩ else if i == 1 then ⟨2,0,0⟩
    else if i == 5 then ⟨-1,1,0⟩ else if i == 6 then ⟨-1,-1,0⟩
    else if i == 2 then ⟨3,1,0⟩ else if i == 11 then ⟨3,-1,0⟩ else ⟨0,0,0⟩)⟩
  for (p,q,a,b) in [(0,1,5,6),(1,0,2,11)] do
    unless ringMancude1966Arms? m [p] a b == some (.first 5 true) &&
        ringMancude1966Arms? m [q,p] a b == some (.first 5 false) do
      throw (IO.userError "dipentyl ring/chain ordering")
  unless ringMancude1966AlkeneReadings? m g 0 1 == some ⟨.Z,.Z,.E,.E⟩ &&
      (ringMancude1966RootInvariantAlkene? m g 0 1).isNone do throw (IO.userError "dipentyl cancellation")
  IO.println "Ring-cis 1,2-dipentylcyclohexene: Z/Z/E/E, all four end comparisons decided at sphere VI."

private def archived : IO Unit := do
  let mut hits := []
  for row in (include_str "random-rings/endocyclic-closure/cases.jsonl").splitOn "\n" do
    unless row.isEmpty do
      let f ← IO.ofExcept (Lean.Json.parse row >>= Lean.fromJson? (α := Fixture))
      if ["exocyclic-003","decyl-0","didecyl-cis","didecyl-trans"].contains (Fixture.name f) then
        let some (m,g) := decode f | throw (IO.userError "bad archive")
        let [axis] := m.bonds.filter (·.kind == .double) | throw (IO.userError "bad axis")
        let p := axis.source
        let q := axis.target
        let got := ringMancude1966AlkeneReadings? m g p q
        let ref := (RingAlkeneConfiguration.fromRaw? m g p q).bind (·.cip?)
        unless got.isSome && got == ref && got == ringMancude1966AlkeneReadings? m g q p do
          throw (IO.userError s!"archive changed {Fixture.name f}")
        hits := Fixture.name f :: hits
        IO.println s!"{Fixture.name f} {repr got}"
  unless hits.length == 4 && hits.eraseDups.length == 4 do throw (IO.userError "archive incomplete")

private def movableBond : IO Unit := do
  let m := molecule 8 5 0 false
  let p := 15
  let q := 16
  let [hp] := ((m.writtenNeighbors p).erase q).erase 14 | throw (IO.userError "first ring H")
  let [hq] := ((m.writtenNeighbors q).erase p).erase 17 | throw (IO.userError "second ring H")
  let g : SpatialConfiguration := ⟨(List.range m.atomCount).map (fun i =>
    if i == p then ⟨0,0,0⟩ else if i == q then ⟨2,0,0⟩
    else if i == 14 then ⟨-1,1,0⟩ else if i == hp then ⟨-1,-1,0⟩
    else if i == 17 then ⟨3,1,0⟩ else if i == hq then ⟨3,-1,0⟩ else ⟨0,0,0⟩)⟩
  unless m.bondOrder p q == 2 && (molecule 8 5 1 false).bondOrder p q == 1 &&
      RingMonoalkeneReport.Exocyclic.cisArm? (fun i => g.positions[i]?) p q 14 hp 17 hq == some true &&
      (ringMancude1966AlkeneReadings? m g p q).isNone do throw (IO.userError "movable Kekulé bond")
  IO.println "Moving the vacancy changes the pendant 15–16 bond from double to single. Its measured cis frame yields no fixed-axis report."

#eval show IO Unit from do
  archived
  dipentyl
  movableBond
  for r in [8,10,12] do
    for n in [3,5,7,9] do
      for v in List.range n do
        for rev in [false,true] do verify r n v rev
  IO.println "144 raw graphs, 288 planar frames. The first difference occurred at sphere VIII, X or XII. Under fresh entry boron won for n=3,5 and lost for n=7,9. After partner entry the pendant always won."

end EndocyclicVacancyReplay
