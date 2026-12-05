import TetraStereo.Engine.RingCorePriorityDirection

/-! Physical distance versus the first unequal layer of fully sorted keys,
with symmetric routes and repeatable pseudorandom polycycles. -/
namespace CoreDistanceChecks
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingCoreDistance RingEndocyclicClosure

private def firstDifference (x y : CanonicalBranchKey) : Option Nat := Id.run do
  let xs := mapCanonicalAtomicLayers x.rule1a
  let ys := mapCanonicalAtomicLayers y.rule1a
  return ((List.range (max xs.length ys.length)).find? fun i => xs[i]? != ys[i]?).map (·+1)

private def verifyArm (m : RawMolecule) (leading shared : List Nat) (p v : Nat) : IO (Option Nat) := do
  let some short := armKey? m (shared ++ [p]) v | throw (IO.userError "short arm refused")
  let some long := armKey? m ((leading ++ shared) ++ [p]) v | throw (IO.userError "long arm refused")
  let observed := firstDifference short long
  let sphere := firstSphere? m shared.reverse leading.reverse p v
  unless observed == sphere && sphere.isNone == (rule1a short long == .eq) do
    throw (IO.userError s!"core {leading} + {shared} to {p}–{v}: BFS {sphere}, sorted tables {observed}")
  let oxideEntry := shared.isEmpty && !leading.isEmpty && m.isTrigonalPyramidalOxidoRootEdge p v
  let expected : Ordering := if sphere.isNone then .eq else if oxideEntry then .lt else .gt
  unless rule1a short long == expected do
    throw (IO.userError s!"core {leading} + {shared} to {p}–{v}: expected {repr expected}, got {repr (rule1a short long)}")
  return sphere

private def reverseRows (m : RawMolecule) : RawMolecule := {m with
  bonds := m.bonds.reverse.map (fun b => {b with source := b.target,target := b.source})
  neighborOrder := (List.range m.atomCount).map fun v => (m.writtenNeighbors v).reverse}

/-- The next junction can be reached through either carbon of the intervening
four-membered ring. Each of the n independent choices preserves length. -/
private def diamonds (n : Nat) : RawMolecule := Id.run do
  let chain := (List.range n).flatMap fun k =>
    let a := 2 + 3*k
    ([⟨a,a+1,.single⟩,⟨a,a+2,.single⟩,⟨a+1,a+3,.single⟩,⟨a+2,a+3,.single⟩] : List RawBond)
  let m : RawMolecule := {
    atoms := List.replicate (3+3*n) (AtomSpec.aliphatic .C)
    bonds := [⟨0,1,.double⟩,⟨0,2,.single⟩,⟨2+3*n,1,.single⟩] ++ chain }
  return m.withExplicitHydrogens

private def step (s : Nat) := (1664525*s + 1013904223) % 4294967296

/-- Draw up to three chords with distinct endpoints on a 7–14 carbon ring
and attach a cyclopropyl group at carbon 2. Every graph undergoes admission. -/
private def sample (seed : Nat) : RawMolecule × Nat := Id.run do
  let mut state := step seed
  let n := 7 + state % 8
  let ring := (List.range n).map fun a => (⟨a,(a+1)%n,if a == 0 then .double else .single⟩ : RawBond)
  let mut bonds := ring
  let mut used : List Nat := []
  for _ in List.range 18 do
    if used.length == 6 then break
    state := step state
    let a := (state / 256) % n
    state := step state
    let b := (state / 256) % n
    if a != b && (a+1)%n != b && (b+1)%n != a && !used.contains a && !used.contains b then
      used := a::b::used
      bonds := ⟨a,b,.single⟩::bonds
  let heavy := (state / 65536) % n
  let m : RawMolecule := {
    atoms := (List.range (n+3)).map fun a =>
      if a == heavy then {AtomSpec.aliphatic .C with isotope? := some 13} else AtomSpec.aliphatic .C
    bonds := bonds ++ [⟨2,n,.single⟩,⟨n,n+1,.single⟩,⟨n+1,n+2,.single⟩,⟨n+2,n,.single⟩] }
  return (m.withExplicitHydrogens,n)

private def oxide : RawMolecule := Id.run do
  let m : RawMolecule := {
    atoms := ([.S,.O,.C,.C,.C] : List Element).map AtomSpec.aliphatic
    bonds := [⟨0,1,.double⟩,⟨0,2,.single⟩,⟨2,3,.single⟩,⟨3,4,.single⟩,⟨4,0,.single⟩] }
  return m.withExplicitHydrogens

/-- At atom 2, the arm through 3 reaches the opposite alkene carbon.
The propyl arm through 4 wins once that return becomes terminal. -/
private def crossing : RawMolecule := Id.run do
  let m : RawMolecule := {
    atoms := List.replicate 7 (AtomSpec.aliphatic .C)
    bonds := [⟨0,1,.double⟩,⟨0,2,.single⟩,⟨2,3,.single⟩,⟨3,1,.single⟩,
      ⟨2,4,.single⟩,⟨4,5,.single⟩,⟨5,6,.single⟩] }
  return m.withExplicitHydrogens

private def firstChild? (k : CanonicalBranchKey) : Option Nat := do
  let (_,n) ← k.sourceOccurrences.find? fun (path,_) => path == [0]
  return n.atom

theorem equal_routes : firstSphere? (diamonds 2) [] [1] 0 2 = some 7 := by decide +kernel
theorem oxido_entry : firstSphere? oxide [] [2] 0 1 = some 2 := by decide +kernel
assert_kernel_only equal_routes
assert_kernel_only oxido_entry

#eval show IO Unit from do
  for g in [crossing,reverseRows crossing] do
    unless g.stereochemicalAdmissible? && g.valenceOK? do throw (IO.userError "invalid crossing graph")
    let some short := armKey? g [0] 2 | throw (IO.userError "missing fresh crossing key")
    let some long := armKey? g [1,0] 2 | throw (IO.userError "missing entered crossing key")
    unless firstChild? short == some 3 && firstChild? long == some 4 &&
        (← verifyArm g [1] [] 0 2) == some 4 do
      throw (IO.userError s!"crossing control: {firstChild? short}, {firstChild? long}, {firstDifference short long}")
  IO.println "On both drawings the highest-ranked child switches from atom 3 to atom 4, and the entire arm loses priority at sphere IV."
  for n in [1,2,3,4,5,12,24,40] do
    let m := diamonds n
    unless m.stereochemicalAdmissible? && m.valenceOK? do throw (IO.userError "invalid diamond graph")
    let expected := some (2*n+3)
    unless firstSphere? m [] [1] 0 2 == expected do throw (IO.userError "wrong diamond distance")
    if n ≤ 5 then
      for g in [m,reverseRows m] do
        unless (← verifyArm g [1] [] 0 2) == expected do throw (IO.userError "wrong diamond key")
  unless (← verifyArm oxide [2] [] 0 1) == some 2 && (← verifyArm oxide [3] [2] 0 1) == none do
    throw (IO.userError "oxido entry or deeper oxygen mismatch")
  let mut changed := 0
  let mut tied := 0
  for seed in List.range 32 do
    let (m,n) := sample (41047+seed)
    unless m.stereochemicalAdmissible? && m.valenceOK? do throw (IO.userError s!"invalid seed {seed}")
    for g in [m,reverseRows m] do
      for (leading,shared,ligand) in [([0],[1],n),([n+1,n],[],3)] do
        if (← verifyArm g leading shared 2 ligand).isSome then
          throw (IO.userError "additional ancestry traversed the blocked attachment atom")
        tied := tied+1
      for (p,delta) in [(0,1),(1,n-1),(seed%n,1)] do
        let atStep := fun i => (p+i*delta)%n
        let v := atStep (n-1)
        for (leading,shared) in [([atStep 1],[]),([atStep 3,atStep 2],[atStep 1]),
            ([atStep 3,atStep 2,atStep 1],[]),([],[atStep 1])] do
          if (← verifyArm g leading shared p v).isSome then changed := changed+1 else tied := tied+1
  unless changed+tied == 896 && changed > 0 && tied > 0 do throw (IO.userError "sample coverage missing")
  IO.println s!"32 seeded polycycles, two presentations: {changed} strict decreases and {tied} ties (896 comparisons, including 128 nonempty prefixes protected by the attachment atom)."
  IO.println "Diamond chains of 1–5 units matched both full-key presentations. Graph-only controls of 12, 24 and 40 units passed; the last gives sphere 83. Cyclic sulfoxide gives sphere II."
end CoreDistanceChecks
