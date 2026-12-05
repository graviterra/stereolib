import TetraStereo.Engine.PublicAPI

/-! Direct replay of the three Kekulé drawings at P-92.1.4.4. Atom indices
0–9 denote 1,2,3,4,4a,5,6,7,8,9. Methyl completes the open bond at C-1. -/
namespace BlueBookMancudePositions
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule

def forms : List (List (Nat × Nat)) := [
  [(4,9),(5,6),(7,8),(0,1),(2,3)],
  [(4,5),(6,7),(8,9),(0,1),(2,3)],
  [(5,6),(7,8),(0,9),(1,2),(3,4)]]

def scaffold (doubles : List (Nat × Nat)) : RawMolecule := Id.run do
  let atoms := (List.range 11).map fun i =>
    if i == 9 then ({element := .N, charge := 1} : AtomSpec)
    else .aliphatic (if i == 1 then .N else .C)
  let ring := ((List.range 10).map (fun i => (i,(i+1)%10))) ++ [(4,9)]
  let bonds := ring.map fun (i,j) =>
    (⟨i,j,if containsUndirectedEdge doubles i j then .double else .single⟩ : RawBond)
  let m : RawMolecule := {atoms,bonds := ⟨0,10,.single⟩ :: bonds}
  return m

/-- A stereogenic alkene carrying the C-3 ligand and 2-pyridyl at one
end and fluorine and H at the other. The fused C-1 retains methyl. -/
def alkene (ds : List (Nat × Nat)) (pyrFlip : Bool) : RawMolecule := Id.run do
  let m := scaffold ds
  let cs := (List.range 6).map fun i =>
    (⟨12+i,12+((i+1)%6),if (i%2 == 0) != pyrFlip then .double else .single⟩ : RawBond)
  let atoms := m.atoms ++ [.aliphatic .C] ++ ((List.range 6).map fun i => AtomSpec.aliphatic (if i == 1 then .N else .C)) ++ [.aliphatic .C,.aliphatic .F]
  let bonds := m.bonds ++ cs ++ [⟨2,11,.single⟩,⟨11,12,.single⟩,⟨11,18,.double⟩,⟨18,19,.single⟩]
  return ({atoms,bonds} : RawMolecule).withExplicitHydrogens

private def face (h : Nat) (flipped : Bool) : LocalizedGenericMarkedRecalculation.Geometry := fun i =>
  let side : ℚ := if flipped then -1 else 1
  if i == 11 then some ⟨0,0,0⟩ else if i == 18 then some ⟨2,0,0⟩
  else if i == 2 then some ⟨-1,1,0⟩ else if i == 12 then some ⟨-1,-1,0⟩
  else if i == 19 then some ⟨3,side,0⟩ else if i == h then some ⟨3,-side,0⟩ else none

/-- The lower digraph in the printed figure, in locant order. -/
def printed : List ℚ := [7,6,13/2,6,19/3,6,6,6,13/2,6]
def weighted : List ℚ := [7,6,19/3,6,19/3,6,6,6,19/3,6]

/-- In this valence-admitted fused five/five model, removing both ends
of the shared edge leaves two odd paths. That edge cannot be doubled. -/
private def forbiddenChord (flip : Bool) : IO Unit := do
  let atoms := (List.range 8).map fun i =>
    if i == 4 then ({element := .N, charge := 1} : AtomSpec) else .aliphatic .C
  let perimeter := (List.range 8).map fun i =>
    (⟨i,(i+1)%8,if (i%2 == 0) != flip then .double else .single⟩ : RawBond)
  let m := ({atoms,bonds := ⟨0,4,.single⟩ :: perimeter} : RawMolecule).withExplicitHydrogens
  let adj := containsUndirectedEdge m.localizedMancudeEdges
  let allowed := RingMancudePositions.positions adj 0 (List.range' 1 7)
  let b := if flip then 7 else 1
  unless m.stereochemicalAdmissible? && adj 0 4 && allowed == [1,7] &&
    (ringMancudePositionLabel? m 0 b).map canonicalLabelValue == some 6 do
    throw (IO.userError "non-realizable ring neighbor counted")
  IO.println s!"fused five/five, flip {flip}: allowed C-1 and C-7; adjacent N-4 excluded"

#eval show IO Unit from do
  for (ds,i) in forms.zipIdx do
    let m := (scaffold ds).withExplicitHydrogens
    unless m.stereochemicalAdmissible? && m.localizedMancudeEdges.length == 11 do
      throw (IO.userError "figure graph rejected")
    for a in List.range 10 do
      let some b := (m.writtenNeighbors a).find? (fun b => m.bondOrder a b == 2) | throw (IO.userError "missing double")
      unless (ringMancudePositionLabel? m a b).map canonicalLabelValue == printed[a]? &&
          (m.mancudeRule1aLabelAuthoritative? a b).map canonicalLabelValue == weighted[a]? do
        throw (IO.userError s!"wrong duplicate label at index {a} in drawing {i}")
    for flip in [false,true] do
      let g := alkene ds flip
      unless g.stereochemicalAdmissible? do throw (IO.userError "alkene graph rejected")
      let [h] := ((g.writtenNeighbors 18).erase 11).erase 19 | throw (IO.userError "missing alkene H")
      for (left,right) in [([11],[18]),([18,11],[11,18])] do
        let orig := RingAlkeneSphereAudit.raw? g left 2 12
        let fixed := ringMancudePositionArms? g left 2 12
        let origR := RingAlkeneSphereAudit.raw? g right 19 h
        let fixedR := ringMancudePositionArms? g right 19 h
        unless orig == some (.first 1 false) && fixed == some (.first 3 true) &&
            origR == some (.first 0 true) && fixedR == origR do
          throw (IO.userError s!"arm order changed in drawing {i+1}")
        let read (side : Bool) (l r : Option RingAlkeneSphereAudit.Decision) : Option AlkeneEZ := do
          let cis ← RingMonoalkeneReport.Exocyclic.cisArm? (face h side) 11 18 2 12 19 h
          return RingEndocyclicClosure.descriptor cis (← l.bind RingAlkeneSphereAudit.strict?)
            (← r.bind RingAlkeneSphereAudit.strict?)
        unless read false orig origR == some .E && read false fixed fixedR == some .Z &&
            read true orig origR == some .Z && read true fixed fixedR == some .E do
          throw (IO.userError "incorrect same-face or exchanged-face assignment")
      IO.println s!"drawing {i+1}, pyridyl flip {flip}: weighted pyridyl II E/Z; local positions fused IV Z/E"
  for flip in [false,true] do forbiddenChord flip
  IO.println "All ten printed labels reproduced on all three drawings."

end BlueBookMancudePositions
