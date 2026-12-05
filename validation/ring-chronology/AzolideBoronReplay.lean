import HeterocycleVacancyWeights
import TetraStereo.Engine.PublicAPI

namespace AzolideBoronReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine
open private armWith? VacancySystem VacancySystem.mk from TetraStereo.Engine.RingMancudePositions

/-- Ring attachment at 0. Carbon 6 of the other arm has the same two
neighbor elements as 0, plus a bond to B(OH)₂. The stereogenic core is 5. -/
private def molecule (ns : List Nat) (v : Nat) (rev alkene : Bool) : RawMolecule := Id.run do
  let element (i : Nat) : Element := if ns.contains i then .N else .C
  let ring := (List.range 5).map fun i =>
    if i == v then
      ({element := element i,charge := -1,explicitHydrogens? := some (if ns.contains i || i == 0 then 0 else 1)} : AtomSpec)
    else AtomSpec.aliphatic (element i)
  let atoms := ring ++ [.aliphatic .C,.aliphatic .C,.aliphatic (element 1),.aliphatic (element 4),
    .aliphatic .B,.aliphatic .O,.aliphatic .O] ++
    (if alkene then [.aliphatic .C,.aliphatic .F] else [.aliphatic .O])
  let ringBonds := (List.range 5).map fun i =>
    (⟨i,(i+1)%5,if ((i+5-v)%5)%2 == 1 then .double else .single⟩ : RawBond)
  let bs : List RawBond := ringBonds ++ [⟨0,5,.single⟩,⟨5,6,.single⟩,⟨6,7,.single⟩,⟨6,8,.single⟩,
    ⟨6,9,.single⟩,⟨9,10,.single⟩,⟨9,11,.single⟩] ++
      (if alkene then [⟨5,12,.double⟩,⟨12,13,.single⟩] else [⟨5,12,.single⟩])
  let m : RawMolecule := {atoms,bonds := if rev then bs.reverse.map (fun b => ⟨b.target,b.source,b.kind⟩) else bs}
  return m.withExplicitHydrogens

private def verify (ns : List Nat) (v : Nat) (rev alkene : Bool) : IO Unit := do
  let m := molecule ns v rev alkene
  unless m.valenceOK? && m.stereochemicalAdmissible? do throw (IO.userError s!"valence {ns} {v}")
  for i in List.range 5 do
    let sum := m.atomZAt ((i+1)%5) + m.atomZAt ((i+4)%5)
    let observed := (ringMancude1966VacancyLabel? m i).map canonicalLabelValue
    unless observed == some ((2*sum : ℚ)/5) do throw (IO.userError s!"label {ns} {v} {i} {repr observed}")
  let senior := ns.contains 1 || ns.contains 4
  let left := ringMancude1966Arms? m [5] 0 6
  unless left == some (.first 1 senior) do throw (IO.userError s!"sphere II {ns} {v} {repr left}")
  if v == 0 && !rev then
    -- Keep every atom and bond, replacing only the ring's duplicate labels.
    let carbonOnly := VacancySystem.mk (List.range 5) [v] (fun _ => ⟨24,5⟩)
    let arm := armWith? m m.localizedMancudeEdges [carbonOnly] [5]
    let comparison : Option RingAlkeneSphereAudit.Decision := do
      return RingAlkeneSphereAudit.scan (← arm 0) (← arm 6)
    unless comparison == some (.first 1 false) do throw (IO.userError "carbon-only control")
  if alkene then
    let [h] := ((m.writtenNeighbors 12).erase 5).erase 13 | throw (IO.userError "alkene H")
    let right := ringMancude1966Arms? m [12] 13 h
    unless right == some (.first 0 true) do throw (IO.userError "fluorine/H order")
    for swap in [false,true] do
      let side : ℚ := if swap then -1 else 1
      let g (i : Nat) : Option CartesianPoint3 :=
        if i == 5 then some ⟨0,0,0⟩ else if i == 12 then some ⟨2,0,0⟩
        else if i == 0 then some ⟨-1,1,0⟩ else if i == 6 then some ⟨-1,-1,0⟩
        else if i == 13 then some ⟨3,side,0⟩ else if i == h then some ⟨3,-side,0⟩ else none
      let actual : Option AlkeneEZ := do
        let cis ← RingMonoalkeneReport.Exocyclic.cisArm? g 5 12 0 6 13 h
        return RingEndocyclicClosure.descriptor cis (← left.bind RingAlkeneSphereAudit.strict?) (← right.bind RingAlkeneSphereAudit.strict?)
      let cfg : SpatialConfiguration := ⟨(List.range m.atomCount).map (fun i => (g i).getD ⟨0,0,0⟩)⟩
      unless actual == some (if senior != swap then .Z else .E) &&
          ringMancude1966Alkene? m cfg 5 12 == actual && ringMancude1966Alkene? m cfg 12 5 == actual do
        throw (IO.userError "E/Z reversal")
      unless (ringMancude1966Alkene? m cfg 0 1).isNone &&
          (ringMancude1966Alkene? m ⟨List.replicate m.atomCount ⟨0,0,0⟩⟩ 5 12).isNone do
        throw (IO.userError "cyclic or degenerate axis")

  else
    let [h] := (((m.writtenNeighbors 5).erase 0).erase 6).erase 12 | throw (IO.userError "carbinol H")
    for mirror in [false,true] do
      let g : SpatialConfiguration := ⟨(List.range m.atomCount).map (fun i =>
        let p : CartesianPoint3 := if i == 0 then ⟨-2,-1,0⟩ else if i == 6 then ⟨2,-1,0⟩
          else if i == 12 then ⟨1,1,1⟩ else if i == h then ⟨-1,1,-1⟩ else ⟨0,0,0⟩
        if mirror then p.reflectX else p)⟩
      let result := ringMancude1966Tetrahedral? m g 5
      unless result == some (if senior != mirror then .S else .R) do throw (IO.userError s!"R/S {ns} {v} {repr result}")

#eval show IO Unit from do
  let sites := [1,2,3,4]
  let patterns := sites.map ([·]) ++ (sites.flatMap fun a => (sites.filter (a < ·)).map ([a,·]))
  for ns in patterns do
    for v in List.range 5 do
      for rev in [false,true] do
        for alkene in [false,true] do verify ns v rev alkene
  let triazole := molecule [1,2,3] 1 false false
  unless triazole.valenceOK? && (ringMancude1966VacancyLabel? triazole 0).isNone do
    throw (IO.userError "unexpected triazolide scope")
  IO.println "200 molecular inputs, 1000 site labels. All 10 nitrogen patterns checked in 5 charge placements, 2 bond-list orientations and 2 stereogenic cores. The carbon-only control loses to boron in all 10 patterns. The historical ring label wins in 7. Both R/S hands and E/Z geometries verified."

end AzolideBoronReplay
