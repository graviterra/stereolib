import TetraStereo.Engine.RingBridgeDisposition
import TetraStereo.Engine.RingMancudeConstitution
import MancudeConstitutionReplay

namespace BetweenaneneReplay
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingBridgeDisposition
open private pyridyl from RationalLeafReplay
open private octyl octylCoords decyl decylCoords from AlkeneRefinementReplay
open private geometry from MancudeConstitutionReplay

/-- The shared bond is 0=1; paths 2..11 and 12..21 each contain ten CH₂. -/
private def molecule (heavy : List Nat) (reverseBonds : Bool := false) : RawMolecule :=
  let atoms := (List.range 22).map fun i =>
    if heavy.contains i then ({element := .C, isotope? := some 13} : AtomSpec) else .aliphatic .C
  let bridge (offset : Nat) :=
    let path := [0] ++ List.range' offset 10 ++ [1]
    (path.zip path.tail).map fun (a,b) => (⟨a,b,.single⟩ : RawBond)
  let bonds := (⟨0,1,.double⟩ : RawBond) :: (bridge 2 ++ bridge 12)
  ({atoms,bonds := if reverseBonds then bonds.reverse.map (fun b => {b with source := b.target, target := b.source})
    else bonds} : RawMolecule).withExplicitHydrogens

/-- Local carriers encode the same-bridge dispositions in the published
structures 13c and 13t. Other coordinates are unused by the frame reader. -/
private def localFrame (m : RawMolecule) (cis : Bool) : SpatialConfiguration :=
  let y : ℚ := if cis then 1 else -1
  ⟨(List.range m.atomCount).map fun i => match i with
    | 0 => ⟨0,0,0⟩ | 1 => ⟨2,0,0⟩ | 2 => ⟨-1,1,0⟩ | 12 => ⟨-1,-1,0⟩
    | 11 => ⟨3,y,0⟩ | 21 => ⟨3,-y,0⟩ | _ => ⟨0,0,0⟩⟩

#eval show IO Unit from do
  for rev in [false,true] do
    let m := molecule [] rev
    unless m.atomCount == 62 && ringMancudeConstitutionalRank? m [0] 2 12 == some .eq &&
        ringMancudeConstitutionalRank? m [1] 11 21 == some .eq do throw (IO.userError "missing tie")
    for cis in [true,false] do
      let g := localFrame m cis
      let w := if cis then Disposition.cis else .trans
      unless (ringMancudeConstitutionalAlkene? m g 0 1).isNone && ringBridgeDisposition? m g 0 1 == some w &&
          ringBridgeDisposition? m g 1 0 == some w do throw (IO.userError "bridge class")
      IO.println s!"C22H40 13{if cis then "c" else "t"} reversed={rev} both ranks tie; same-bridge {repr w}"
  for i in List.range' 2 20 do
    let m := molecule [i]
    for cis in [true,false] do
      let g := localFrame m cis
      unless ringMancudeConstitutionalAlkene? m g 0 1 == some (if cis then .Z else .E) &&
          ringBridgeDisposition? m g 0 1 == some (if cis then .cis else .trans) do
        throw (IO.userError s!"single label {i}")
  IO.println "All 20 single bridge-carbon labels: 13c geometry gives Z, 13t gives E."
  for cis in [true,false] do
    let m := molecule [2,21]
    let g := localFrame m cis
    unless ringMancudeConstitutionalAlkene? m g 0 1 == some (if cis then .E else .Z) &&
        ringBridgeDisposition? m g 0 1 == some (if cis then .cis else .trans) do throw (IO.userError "crossed labels")
  IO.println "Opposite-bridge attachment labels: 13c geometry gives E, 13t gives Z."
  for (m,g,p,q) in [(octyl,octylCoords,13,7),(decyl,decylCoords,35,16)] do
    unless ringBridgeDisposition? m g p q == some .cis do throw (IO.userError "saved ring geometry")
    IO.println s!"saved {p}-{q}: ring bridge is cis, independently of priority."
  let openArms := pyridyl none false true
  unless (ringBridgeDisposition? openArms (geometry openArms false) 0 1).isNone do throw (IO.userError "disconnected pendants")
  IO.println "Identical independent pyridyl pendants have no bridge disposition."

private def smiles (openMark closeMark : String) :=
  "C" ++ openMark ++ "1CCCCCCCCC/C2=C" ++ closeMark ++ "1CCCCCCCCCC2"

#eval show IO Unit from do
  for (a,b,w) in [("","/",Disposition.trans),("\\","",.trans),("\\","/",.trans),
      ("","\\",.cis),("/","",.cis),("/","\\",.cis)] do
    let text := smiles a b
    unless ringBridgeDispositionFromSmiles? text == some w do throw (IO.userError s!"direction: {text}")
    IO.println s!"{text} -> {repr w}"
  for (a,b) in [("/","/"),("\\","\\")] do
    unless (parseOpenSMILES (smiles a b)).isOk == false do throw (IO.userError "conflicting ring direction accepted")
  unless (ringBridgeDispositionFromSmiles? (smiles "" "")).isNone do throw (IO.userError "missing direction")
  IO.println "Conflicting ring-end directions and incomplete directional evidence refused."

end BetweenaneneReplay
