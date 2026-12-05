import TetraStereo.Engine.RingDetachedExterior

/-! Whole-core and fresh endpoint controls on a cyclooctene carrying a
long alkyl arm terminating in one or two additional rings. -/
namespace DetachedPolycycles
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneLocality RingDetachedExterior

open private polycyclicReferences? from TetraStereo.Engine.RingAlkeneLocality

private def skeleton (size : Nat) (fused multiple openAxis : Bool) : RawMolecule := Id.run do
  let octene := (List.range (if openAxis then 7 else 8)).map fun i =>
    (⟨i,(i+1)%8,if i == 0 then .double else .single⟩ : RawBond)
  let alkyl := (List.range 8).map fun i => (⟨if i == 0 then 0 else i+7,i+8,.single⟩ : RawBond)
  let remote := (List.range size).map fun i =>
    (⟨16+i,16+(i+1)%size,if multiple && i == 1 then .double else .single⟩ : RawBond)
  let bridge : List RawBond := if fused then [⟨17,16+size,.single⟩,⟨18,16+size,.single⟩] else []
  let total := 16+size+(if fused then 1 else 0)
  let m : RawMolecule := {
    atoms := List.replicate total (.aliphatic .C)
    bonds := octene ++ alkyl ++ [⟨15,16,.single⟩] ++ remote ++ bridge }
  return m.withExplicitHydrogens

/-- Coordinates of the four references alone enter the E/Z readout. -/
private def geometry (m : RawMolecule) (cis : Bool) : SpatialConfiguration :=
  let right : ℚ := if cis then 1 else -1
  let pts := (List.range m.atomCount).map fun i =>
    if i == 0 then (⟨0,0,0⟩ : CartesianPoint3) else if i == 1 then ⟨4,0,0⟩
    else if i == 7 then ⟨-1,1,0⟩ else if i == 8 then ⟨-1,-1,0⟩
    else if i == 2 then ⟨5,right,0⟩
    else if (m.writtenNeighbors 1).contains i then ⟨5,-right,0⟩
    else ⟨i,0,1⟩
  ⟨pts⟩

private def check (m : RawMolecule) (size : Nat) (multiple : Bool) : IO Unit := do
  let site := Site.mk m 0 1 7 8
  let path := (List.range' 9 8).map fun a => (a,0)
  let probe := fun steps => exteriorAt? site (path ++ steps) [0] 0 8 false
  -- The two orientations around the remote ring each reach 17 as a real
  -- occurrence. A completed lap returns to a terminal copy of 16.
  let reverseArm := ((List.range' 17 (size-1)).reverse.map fun a => (a,0))
  unless probe [(17,0)] == some (17,.real) && probe reverseArm == some (17,.real) &&
      probe (reverseArm ++ [(16,0)]) == some (16,.closure) &&
      (probe (reverseArm ++ [(16,0),(15,0)])).isNone do
    throw (IO.userError "remote cycle did not preserve both independent real paths and its terminal closure")
  unless probe [(17,0),(18,1)] == (if multiple then some (18,.multiple) else none) &&
      (probe [(17,0),(18,1),(17,0)]).isNone do throw (IO.userError "wrong multiple-bond copy")
  let some _ := checkedDetachment? site | throw (IO.userError "complete detached and production layers disagree")
  unless order? .independent true site == some .gt && order? .wholeBond true site == some .lt do
    throw (IO.userError "octyl endpoint no longer discriminates core conventions")
  for cis in [true,false] do
    let g := geometry m cis
    let expected : Option AlkeneEZ := some (if cis then .E else .Z)
    unless detachedBond? m g 0 1 == expected && detachedBond? m g 1 0 == expected do
      throw (IO.userError "unexpected E/Z at selected polycyclic bond")

private def run : IO Unit := do
  let mut cases := 0
  for size in List.range' 3 6 do
    for fused in [false,true] do
      for multiple in [false,true] do
        let m := skeleton size fused multiple false
        for flip in [false,true] do
          let graph := if flip then {m with
            bonds := m.bonds.reverse.map fun b => {b with source := b.target, target := b.source}
            neighborOrder := (List.range m.atomCount).map fun i => (m.writtenNeighbors i).reverse }
            else m
          check graph size multiple
          cases := cases+1
  let bridge := skeleton 5 true false true
  unless RingAlkeneConfiguration.supported bridge && bridge.bonds.length > bridge.atomCount &&
      bridge.bondOrder 0 1 == 2 && (polycyclicReferences? bridge 0 1).isNone &&
      (detachedBond? bridge (geometry bridge true) 0 1).isNone do
    throw (IO.userError "selected bridge presented as endocyclic")
  IO.println s!"{cases} polycyclic presentations passed, 192 directed E/Z readings, cut-axis bridge rejected."
#eval run
end DetachedPolycycles
