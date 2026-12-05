import TetraStereo.Engine.RingCorePriorityDirection

/-! Ring controls for prefixing an actual bonded core route. -/
namespace CorePrefixChecks
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingCorePrefix RingEndocyclicClosure
open Rule1bRepresentedProfileFidelity (representedRule1bObservation)

private def oxido (e : Element) : RawMolecule := Id.run do
  let ring : List RawBond := [⟨0,1,.double⟩,⟨0,2,.single⟩,⟨2,3,.single⟩,⟨3,4,.single⟩,⟨4,0,.single⟩]
  let extra := e == .P
  let atoms := [e,.O,.C,.C,.C] ++ (if extra then [.C] else [])
  let m : RawMolecule := {
    atoms := atoms.map AtomSpec.aliphatic
    bonds := ring ++ (if extra then [⟨0,5,.single⟩] else [])}
  return m.withExplicitHydrogens

private def oxidoReading (e : Element) : Option (Bool × Bool × Ordering × Nat × Nat) := do
  let m := oxido e
  let short ← armKey? m [0] 1
  let long ← armKey? m [2,0] 1
  return (exposed m [2] (m.atomCount+1) (tip 1 0 []),changes m [] [2] 0 1 (m.atomCount+1),
    rule1a short long,(short.rule1a.getD 1 []).length,(long.rule1a.getD 1 []).length)

/-- On two cyclic oxides the extra ancestor affects the very first outward
sphere, even though no return into the added history is exposed. -/
theorem cyclic_oxides : oxidoReading .P = some (false,true,.lt,0,1) ∧
    oxidoReading .S = some (false,true,.lt,0,1) := by decide +kernel

assert_kernel_only cyclic_oxides

/-- The ring is P/S=O⁺–X–C–C–P/S. Entering via X–C–C restores the
parent π copy while making X a ring duplicate and pruning its descendants. -/
private def oxoniumRing (center attached : Element) : RawMolecule := Id.run do
  let oxygen := {AtomSpec.aliphatic .O with charge := 1, explicitHydrogens? := some 0}
  let m : RawMolecule := {
    atoms := [AtomSpec.aliphatic center,oxygen,AtomSpec.aliphatic attached,.aliphatic .C,.aliphatic .C,
      .aliphatic .C] ++ (if center == .P then [.aliphatic .C] else [])
    bonds := [⟨0,1,.double⟩,⟨1,2,.single⟩,⟨2,3,.single⟩,⟨3,4,.single⟩,⟨4,0,.single⟩,⟨0,5,.single⟩] ++
      (if center == .P then [⟨0,6,.single⟩] else []) }
  return m.withExplicitHydrogens

private def checkOxonium (m : RawMolecule) (before after : List ℚ) : IO Unit := do
  unless m.stereochemicalAdmissible? && m.valenceOK? do throw (IO.userError "oxonium graph refused")
  let some x := armKey? m [0] 1 | throw (IO.userError "fresh oxonium key refused")
  let some y := armKey? m [2,3,4,0] 1 | throw (IO.userError "entered oxonium key refused")
  let row := fun k : CanonicalBranchKey => ((mapCanonicalAtomicLayers k.rule1a).getD 1 []).map Prod.snd
  unless row x == before && row y == after && x.nodeCount > y.nodeCount &&
      exposed m [4,3,2] (m.atomCount+1) (tip 1 0 []) &&
      RingCoreDistance.firstSphere? m [] [4,3,2] 0 1 == some 2 && rule1a x y == .lt do
    throw (IO.userError s!"oxonium failure: {row x} vs {row y}, sizes {x.nodeCount} vs {y.nodeCount}")
  IO.println s!"Sphere II {row x} to {row y}: extended arm ranks higher with {y.nodeCount} occurrences versus {x.nodeCount}."

private def pyridyl : RawMolecule := Id.run do
  let ring := (List.range 8).map fun i =>
    (⟨i,(i+1)%8,if i == 0 then .double else .single⟩ : RawBond)
  let pyridine := (List.range 6).map fun i =>
    (⟨8+i,8+(i+1)%6,if i%2 == 0 then .double else .single⟩ : RawBond)
  let m : RawMolecule := {
    atoms := (List.range 14).map fun i => .aliphatic (if i == 9 then .N else .C)
    bonds := ring ++ [⟨0,8,.single⟩] ++ pyridine }
  return m.withExplicitHydrogens

private def checkDepth (m : RawMolecule) (old add : List Nat) (p v fuel : Nat) (expected : Bool) :
    IO Unit := do
  let read := m.buildCanonicalBranchKeyAuthoritativeWithRule1b representedRule1bObservation fuel
  let some x := read (tip v p old) | throw (IO.userError "short key unavailable")
  let some y := read (tip v p (old ++ add)) | throw (IO.userError "long key unavailable")
  unless changes m old add p v fuel == expected && (rule1a x y != .eq) == expected do
    throw (IO.userError s!"entry {p}–{v}, history {old} + {add}, depth {fuel}: expected {expected}")

private def checkPaths (m : RawMolecule) (reversePath : List Nat) (remaining : Nat) : IO Nat := do
  let p := reversePath.head!
  let old := reversePath.tail
  let mut checks := 0
  for v in m.writtenNeighbors p do
    if v ∈ reversePath then continue
    let some y := armKey? m reversePath.reverse v | throw (IO.userError "valid extended arm refused")
    for split in List.range (old.length+1) do
      let kept := old.take split
      let added := old.drop split
      let some x := armKey? m (p::kept).reverse v | throw (IO.userError "valid short arm refused")
      unless changes m kept added p v (m.atomCount+1) == (rule1a x y != .eq) do
        throw (IO.userError s!"criterion differs at {reversePath}, ligand {v}, split {split}")
      let direction := RingCorePriorityDirection.predictedOrder m kept added p v
      let sphere := RingCoreDistance.firstSphere? m kept added p v
      let xs := mapCanonicalAtomicLayers x.rule1a
      let ys := mapCanonicalAtomicLayers y.rule1a
      unless rule1a x y == direction do throw (IO.userError "incorrect full arm direction")
      for k in List.range (max xs.length ys.length + 1) do
        let expected := if sphere.any (· ≤ k) then direction else .eq
        unless RingRationalLigand.compareTable (xs.take k) (ys.take k) == expected do
          throw (IO.userError s!"wrong direction through sphere {k}, route {reversePath}, split {split}")
      checks := checks+1
    match remaining with
    | 0 => pure ()
    | n+1 =>
      if 1 < m.atomZAt v then
        checks := checks + (← checkPaths m (v::reversePath) n)
  return checks
termination_by remaining

#eval show IO Unit from do
  for (center,attached,before,after) in
      ([(.S,.C,[6],[16,6]),(.S,.S,[16],[16,16]),(.P,.S,[16],[16,15])] :
        List (Element × Element × List ℚ × List ℚ)) do
    checkOxonium (oxoniumRing center attached) before after
  let mut total := 0
  for e in [Element.S,Element.P] do
    let m := oxido e
    unless m.stereochemicalAdmissible? && m.valenceOK? && m.isTrigonalPyramidalOxidoRootEdge 0 1 do
      throw (IO.userError "invalid cyclic oxido control")
    checkDepth m [] [2] 0 1 0 false
    checkDepth m [] [2] 0 1 1 true
    checkDepth m [2] [3,4] 0 1 (m.atomCount+1) false
    let some x := armKey? m [0] 1 | throw (IO.userError "fresh oxido arm refused")
    let some y := armKey? m [2,0] 1 | throw (IO.userError "entered oxido arm refused")
    unless !exposed m [2] (m.atomCount+1) (tip 1 0 []) && rule1a x y == .lt &&
        (x.rule1a.getD 1 []).isEmpty && (y.rule1a.getD 1 []).length == 1 do
      throw (IO.userError "unexpected oxido sphere II")
  let m := pyridyl
  let some k := armKey? m [0] 8 | throw (IO.userError "pyridyl arm refused")
  unless ((mapCanonicalAtomicLayers k.rule1a).getD 1 []).any (fun e => e.2 == 13/2) do
    throw (IO.userError "missing fractional π label")
  checkDepth m [] [1] 0 8 (m.atomCount+1) false
  checkDepth m [] [1] 0 7 6 false
  checkDepth m [] [1] 0 7 7 true
  for g in [oxido .S,oxido .P,pyridyl] do
    for mirroredRows in [false,true] do
      let graph := if mirroredRows then {g with
        bonds := g.bonds.reverse.map (fun b => {b with source := b.target, target := b.source})
        neighborOrder := (List.range g.atomCount).map fun v => (g.writtenNeighbors v).reverse} else g
      for root in List.range graph.atomCount do
        if 1 < graph.atomZAt root then
          total := total + (← checkPaths graph [root] 3)
  unless total == 2838 do throw (IO.userError s!"expected 2838 route comparisons, reached {total}")
  IO.println s!"{total} complete arm comparisons and all their observed prefixes passed, including sulfur and phosphorus oxides, pyridyl 13/2, and both graph presentations."
end CorePrefixChecks
