import NitrogenAxisGeometry
import RingRawAuditReplay
import TetraStereo.Engine.PublicAPI

namespace NitrogenAxisReturn
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingEndocyclicClosure
open private Fixture Fixture.name decode from RingRawAuditReplay

private def c := AtomSpec.aliphatic .C
private def n := AtomSpec.aliphatic .N
private def o := AtomSpec.aliphatic .O

private def phenyl (start phase : Nat) : List RawBond :=
  (List.range 6).map fun i => ⟨start+i,start+(i+1)%6,if (i+phase)%2 == 0 then .double else .single⟩

/-- Rational planar coordinates for the real ligands used in the source drawing. -/
private def frame (m : RawMolecule) (left right : Nat) (otherLeft otherRight : Option Nat)
    (together : Bool) : SpatialConfiguration :=
  let s : ℚ := if together then 1 else -1
  ⟨(List.range m.atomCount).map fun i =>
    if i == 0 then ⟨0,0,0⟩ else if i == 1 then ⟨2,0,0⟩
    else if i == left then ⟨-1,1,0⟩ else if i == right then ⟨3,s,0⟩
    else if some i == otherLeft then ⟨-1,-1,0⟩ else if some i == otherRight then ⟨3,-s,0⟩
    else ⟨0,0,0⟩⟩

private def check (m : RawMolecule) (g : SpatialConfiguration) (a : Alternatives) : IO Unit := do
  unless m.valenceOK? && m.stereochemicalAdmissible? do throw (IO.userError "invalid graph")
  let result := ringMancude1966PlanarReadings? m g 0 1
  unless result == some a && ringMancude1966PlanarReadings? m g 1 0 == some a do
    throw (IO.userError s!"planar readings: {repr result}, expected {repr a}")
  -- Exchange the physical atom IDs so the nitrogen can be the smaller index.
  let swap (i : Nat) := if i == 0 then 1 else if i == 1 then 0 else i
  let x :: y :: rest := m.atoms | throw (IO.userError "missing axis atoms")
  let p :: q :: points := g.positions | throw (IO.userError "missing axis coordinates")
  let permuted : RawMolecule := {
    atoms := y :: x :: rest
    bonds := m.bonds.map fun b => ⟨swap b.source,swap b.target,b.kind⟩}
  let exchanged : Alternatives := ⟨a.independent,a.bothEntered,a.secondRoot,a.firstRoot⟩
  unless ringMancude1966PlanarReadings? permuted ⟨q :: p :: points⟩ 0 1 == some exchanged do
    throw (IO.userError "renumbered physical ends")

private def same (d : AlkeneEZ) : Alternatives := ⟨d,d,d,d⟩

private def sources : IO Unit := do
  for i in [0,1] do
    for j in [0,1] do
      let azo := ({atoms := [n,n] ++ List.replicate 12 c, bonds :=
        [⟨0,1,.double⟩,⟨0,2,.single⟩,⟨1,8,.single⟩] ++ phenyl 2 i ++ phenyl 8 j} : RawMolecule).withExplicitHydrogens
      let bonds : List RawBond := [⟨0,1,.double⟩,⟨1,2,.single⟩,⟨0,3,.single⟩,⟨0,9,.single⟩] ++
        phenyl 3 i ++ phenyl 9 j
      let neutral : RawMolecule := {atoms := [c,n,o] ++ List.replicate 12 c,bonds}
      let oxime := ({atoms := neutral.atoms ++ [.aliphatic .Cl],bonds := bonds ++ [⟨6,15,.single⟩]}
        : RawMolecule).withExplicitHydrogens
      for h in [[0],[1,0]] do
        unless ringMancude1966Arms? oxime h 3 9 == some (.first 4 true) do throw (IO.userError "para chlorine")
      for together in [true,false] do
        let d : AlkeneEZ := if together then .Z else .E
        check azo (frame azo 2 8 none none together) (same d)
        check oxime (frame oxime 3 2 (some 9) none together) (same d)
      let m := neutral.withExplicitHydrogens
      unless (ringMancude1966PlanarReadings? m (frame m 3 2 (some 9) none true) 0 1).isNone do
        throw (IO.userError "identical phenyls")
      let absent := (frame azo 2 8 none none true).positions.set 8 ⟨3,0,0⟩
      unless (ringMancude1966PlanarReadings? azo ⟨absent⟩ 0 1).isNone do throw (IO.userError "axial ray")
      let oneSide := (frame oxime 3 2 (some 9) none true).positions.set 9 ⟨-2,1,0⟩
      unless (ringMancude1966PlanarReadings? oxime ⟨oneSide⟩ 0 1).isNone do throw (IO.userError "carbon frame")
  let benzaldoxime : RawMolecule := {
    atoms := [c,n,o] ++ List.replicate 6 c
    bonds := [⟨0,1,.double⟩,⟨1,2,.single⟩,⟨0,3,.single⟩] ++ phenyl 3 0}
  let benzaldoxime := benzaldoxime.withExplicitHydrogens
  let [h] := ((benzaldoxime.writtenNeighbors 0).erase 1).erase 3 | throw (IO.userError "aldoxime H")
  check benzaldoxime (frame benzaldoxime 3 2 (some h) none false) (same .E)
  -- Replacing the lone pair by a second real nitrogen substituent gives an iminium ion.
  let iminium : RawMolecule := {
    atoms := [c,{n with charge := 1},c,c,o]
    bonds := [⟨0,1,.double⟩,⟨0,2,.single⟩,⟨1,3,.single⟩,⟨1,4,.single⟩]}
  let m := iminium.withExplicitHydrogens
  let [hc] := ((m.writtenNeighbors 0).erase 1).erase 2 | throw (IO.userError "iminium H")
  unless m.valenceOK? && (ringMancude1966PlanarReadings? m (frame m 2 3 (some hc) (some 4) true) 0 1).isNone do
    throw (IO.userError "charged nitrogen")
  IO.println "Blue Book: Z-diphenyldiazene and Z-para-chlorobenzophenone oxime. Chlorine decides in sphere V. Blackwood et al.: E-benzaldoxime."

private def azaRing (size : Nat) (terminalN : Bool) (methyls : Nat) (reverseEdges : Bool) : RawMolecule :=
  let stop := 2*size-2
  let ring := (List.range size).map fun i =>
    (⟨i,(i+1)%size,if i == 0 then .double else .single⟩ : RawBond)
  let tail := (List.range (size-2)).map fun i => (⟨size+i,size+i+1,.single⟩ : RawBond)
  let methyl := (List.range methyls).map fun i => (⟨stop,stop+i+1,.single⟩ : RawBond)
  let bs := ring ++ [⟨0,size,.single⟩] ++ tail ++ methyl
  let atoms := [c,n] ++ List.replicate (stop-2) c ++ [if terminalN then n else c] ++ List.replicate methyls c
  ({atoms,bonds := if reverseEdges then bs.reverse.map (fun e => ⟨e.target,e.source,e.kind⟩) else bs}
    : RawMolecule).withExplicitHydrogens

private def returns : IO Unit := do
  for r in [8,10,12] do
    let ringBonds := (List.range r).map fun i =>
      (⟨i,(i+1)%r,if i == 0 then .double else .single⟩ : RawBond)
    let diazene := ({atoms := [n,n] ++ List.replicate (r-2) c,bonds := ringBonds} : RawMolecule).withExplicitHydrogens
    for cis in [true,false] do
      check diazene (frame diazene (r-1) 2 none none cis) (same (if cis then .Z else .E))
    for (terminalN,methyls) in [(false,1),(true,0),(true,1),(true,2)] do
      for rev in [false,true] do
        let m := azaRing r terminalN methyls rev
        let freshWins := !terminalN || methyls < 2
        let enteredWins := !terminalN
        let df := if !terminalN then r-2 else if methyls == 2 then r else r-1
        let de := if terminalN then r-1 else r-2
        let cmp := ringMancude1966Arms? m
        let f := cmp [0] (r-1) r
        let e := cmp [1,0] (r-1) r
        unless f == some (.first df freshWins) && e == some (.first de enteredWins) do
          throw (IO.userError s!"r={r} N={terminalN} methyl={methyls}: {repr f}, {repr e}")
        unless (cmp [0,1] (r-1) r).isNone do throw (IO.userError "reversed traversal reached a carbon arm")
        if terminalN && !rev then
          let rows := EndocyclicVacancyThreshold.rows m
          let some ring := rows [0] (r-1) | throw (IO.userError "fresh ring rows")
          let some pendant := rows [0] r | throw (IO.userError "pendant rows")
          let some [(p,x),(q,y)] := ring[r-1]? | throw (IO.userError "return shape")
          let count : Fin 3 := ⟨methyls%3,Nat.mod_lt _ (by decide)⟩
          unless ring.length == r && (x,y) == (6,6) && ring.take (r-1) == pendant.take (r-1) &&
              rows [1,0] (r-1) == some (ring.take (r-1)) && rows [1,0] r == some pendant &&
              pendant[r-1]? == some (NitrogenAxisGeometry.nitrogenRow (p,q) count) &&
              (methyls != 2 || pendant.length > r) do throw (IO.userError "imine theorem frontier")
        for cis in [true,false] do
          let fresh := descriptor cis freshWins true
          let entered := descriptor cis enteredWins true
          check m (frame m (r-1) 2 (some r) none cis) ⟨fresh,entered,fresh,entered⟩
  IO.println "24 cyclic imine graphs, 48 frames. Ring N beats chain C in sphere r−1. With terminal NH2 or NHMe, fresh and entered disagree in sphere r. With NMe2, fresh loses in r+1 and entered loses in r. Three endocyclic N=N controls give unanimous Z/E on their respective cis/trans frames."

private def archived : IO Unit := do
  let mut count := 0
  for line in (include_str "random-rings/endocyclic-closure/cases.jsonl").splitOn "\n" do
    unless line.isEmpty do
      let f ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Fixture))
      if ["exocyclic-003","decyl-0"].contains (Fixture.name f) then
        let some (m,g) := decode f | throw (IO.userError "fixture")
        let [bond] := m.bonds.filter (·.kind == .double) | throw (IO.userError "axis")
        let got := ringMancude1966PlanarReadings? m g bond.source bond.target
        unless got == some ⟨.Z,.E,.E,.Z⟩ do throw (IO.userError "archived return")
        count := count+1
  unless count == 2 do throw (IO.userError "missing saved graph")
  IO.println "Saved cis octylcyclooctene and decylcyclodecene: Z/E/E/Z."

#eval show IO Unit from do
  sources
  returns
  archived
end NitrogenAxisReturn
