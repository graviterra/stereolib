import TetraStereo.Engine.RingConstitutionalRoutes

/-! Compare the route search with full keys built independently on every
simple history of small graphs. Large diamond families use a shallow proof. -/
namespace RoutePriorityBoundsChecks
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRoutePriorityBounds RingEndocyclicClosure

private def graph (elements : List Element) (bonds : List RawBond) : RawMolecule :=
  ({atoms := elements.map AtomSpec.aliphatic,bonds := bonds} : RawMolecule).withExplicitHydrogens

private def routes (m : RawMolecule) (allowed : List Nat) (p a c : Nat) :
    Nat → List Nat → List (List Nat)
  | 0,past => [past]
  | n+1,past =>
    let neighbors := (m.writtenNeighbors (past.headD p)).filter fun w =>
      allowed.contains w && !(p::a::c::past).contains w
    past :: neighbors.flatMap fun w => routes m allowed p a c n (w::past)

private def observed (m : RawMolecule) (p a c : Nat) (past : List Nat) : IO Ordering := do
  let some x := armKey? m (past ++ [p]) a | throw (IO.userError "first production arm refused")
  let some y := armKey? m (past ++ [p]) c | throw (IO.userError "second production arm refused")
  return rule1a x y

private def check (m : RawMolecule) (allowed : List Nat) (p a c : Nat) : IO (Nat × Nat) := do
  unless m.stereochemicalAdmissible? && m.valenceOK? do throw (IO.userError "invalid graph")
  let paths := routes m allowed p a c allowed.length []
  let mut failures := []
  for past in paths do
    if (← observed m p a c past) != .gt then failures := past :: failures
  for probe in [0,1,4] do
    let found := counterexample? m allowed p a c probe
    match found with
    | none =>
      unless failures.isEmpty do throw (IO.userError s!"missed failing route {failures.head!}")
    | some past =>
      unless failures.contains past do throw (IO.userError s!"invalid counterexample {past}")
  return (paths.length,failures.length)

private def coupled : RawMolecule := graph (List.replicate 11 .C)
  [⟨0,1,.double⟩,⟨0,2,.single⟩,⟨0,3,.single⟩,⟨2,4,.single⟩,⟨3,5,.single⟩,
   ⟨4,1,.single⟩,⟨5,1,.single⟩,⟨4,6,.single⟩,⟨5,7,.single⟩,⟨6,8,.single⟩,⟨8,9,.single⟩,⟨7,10,.single⟩]

private def oxide : RawMolecule := graph [.S,.O,.O,.C,.C]
  [⟨0,1,.double⟩,⟨0,2,.single⟩,⟨0,3,.single⟩,⟨2,4,.single⟩,⟨4,3,.single⟩]

/-- The cyclobutene has a methyl substituent on one end and a chain
of n diamonds on the other. Every diamond offers two simple routes. -/
private def diamonds (n : Nat) : RawMolecule := Id.run do
  let edges := (List.range n).flatMap fun k =>
    let a := 5 + 3*k
    ([⟨a,a+1,.single⟩,⟨a,a+2,.single⟩,⟨a+1,a+3,.single⟩,⟨a+2,a+3,.single⟩] : List RawBond)
  return graph (List.replicate (6+3*n) .C)
    ([⟨0,1,.double⟩,⟨0,2,.single⟩,⟨2,4,.single⟩,⟨4,1,.single⟩,⟨0,3,.single⟩,⟨1,5,.single⟩] ++ edges)

#eval show IO Unit from do
  let m := coupled
  let pair ← check m [1] 0 2 3
  unless pair == (2,0) && !dominates m ⟨[],[1]⟩ (m.atomCount+1) 0 2 3 do
    throw (IO.userError s!"expected correlated win with overlapping bounds, got {pair}")
  IO.println "Coupled returns: both physical histories choose atom 2, although even the full-depth extremal comparison cannot certify it."
  let witnesses := [1,4,5]
  let some longer := counterexample? m witnesses 0 2 3 4
    | throw (IO.userError "failed to find the deeper reversal")
  unless longer == [4,1] && (← observed m 0 2 3 longer) == .lt do
    throw (IO.userError s!"unexpected longer reversal {longer}")
  IO.println s!"Fresh and partner-entered priorities agree. Extending through atom 4 reverses the production comparison on history {longer}."
  let mut count := 0
  let reversed := {m with
    bonds := m.bonds.reverse
    neighborOrder := (List.range m.atomCount).map fun v => (m.writtenNeighbors v).reverse}
  for g in [m,reversed] do
    for allowed in [[1,4,5],[1,4,5,6,7,8,9,10]] do
      for (a,c) in [(2,3),(3,2)] do
        count := count + (← check g allowed 0 a c).1
  unless (← check oxide [3] 0 1 2) == (2,1) &&
      (← observed oxide 0 1 2 []) == .lt && (← observed oxide 0 1 2 [3]) == .gt do
    throw (IO.userError "fresh oxido entry was incorrectly pooled with entered entry")
  let small := diamonds 0
  let geometry := (⟨List.replicate small.atomCount ⟨0,0,0⟩⟩ : SpatialConfiguration)
  unless RingRoutePriorityBounds.fromRaw? small geometry 1 == some (.omitted) do
    throw (IO.userError "four-membered ring lost its naming omission")
  for n in [0,1,2,32] do
    let g := diamonds n
    let all := List.range g.atomCount
    unless g.stereochemicalAdmissible? && g.valenceOK? && dominates g ⟨[],all⟩ 1 0 2 3 &&
        (counterexample? g all 0 2 3 1).isNone do throw (IO.userError s!"diamond failure at {n}")
    if n == 32 then
      let [a,c,_] := (g.writtenNeighbors 3).erase 0 | throw (IO.userError "missing methyl hydrogens")
      let label := {g with atoms := g.atoms.set a {AtomSpec.aliphatic .H with isotope? := some 2}}
      unless RingConstitutionalRoutes.terminalMassWins label 3 a c &&
          RingConstitutionalRoutes.report? label all [] 3 a c 0 == some .uniform do
        throw (IO.userError "terminal isotope route certificate failed")
      IO.println "D outranks H across every route through the 32-diamond graph at probe zero."
    if n ≤ 2 then count := count + (← check g (List.range (6+3*n)) 0 2 3).1
  IO.println s!"{count} additional explicit history comparisons checked at three probe depths. The oxido end reverses. One sphere-II certificate covers a 32-diamond corridor."
end RoutePriorityBoundsChecks
