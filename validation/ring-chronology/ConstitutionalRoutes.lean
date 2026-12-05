import TetraStereo.Engine.RingConstitutionalRoutes

/-! Mass and represented-distance controls for complete, route-uniform ligand priorities. -/
namespace ConstitutionalRoutesChecks
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingConstitutionalRoutes RingEndocyclicClosure

private def carbon := AtomSpec.aliphatic .C
private def heavy := {carbon with isotope? := some 13}
private def hydrogen := AtomSpec.aliphatic .H

private def chain (atoms : List Nat) : List RawBond :=
  (atoms.zip atoms.tail).map fun (a,b) => ⟨a,b,.single⟩

/-- The ring carbon 0 is doubly bonded to 1 bearing D and H. -/
private def methylidene (size isotope : Nat) : RawMolecule := Id.run do
  let ring := List.range' 4 (size-1)
  let atoms := [carbon,carbon,{hydrogen with isotope? := some 2},hydrogen] ++ List.replicate (size-1) carbon
  let m : RawMolecule := {
    atoms := atoms.set isotope heavy
    bonds := [⟨0,1,.double⟩,⟨1,2,.single⟩,⟨1,3,.single⟩] ++ chain (0::ring ++ [0]) }
  return m.withExplicitHydrogens

/-- Two symmetric eight-membered rings share the C=C. Each bears a spiro
cyclopentane. The upper spiro ring carries the only heavy carbon. -/
private def dispiro : RawMolecule := Id.run do
  let upper := List.range' 2 6
  let lower := List.range' 8 6
  let m : RawMolecule := {
    atoms := (List.replicate 22 carbon).set 14 heavy
    bonds := [⟨0,1,.double⟩] ++ chain (0::upper ++ [1]) ++ chain (0::lower ++ [1]) ++
      chain [4,14,15,16,17,4] ++ chain [10,18,19,20,21,10] }
  return m.withExplicitHydrogens

/-- Only the six axis and exterior reference positions enter the sign test. -/
private def coordinates (m : RawMolecule) (a c x y : Nat) (opposite : Bool) : SpatialConfiguration :=
  let side : ℚ := if opposite then -1 else 1
  ⟨(List.range m.atomCount).map fun v =>
    if v == 0 then ⟨0,0,0⟩ else if v == 1 then ⟨1,0,0⟩ else
    if v == a then ⟨-1,1,0⟩ else if v == c then ⟨-1,-1,0⟩ else
    if v == x then ⟨2,side,0⟩ else if v == y then ⟨2,-side,0⟩ else ⟨0,0,0⟩⟩

private def massSphere (x y : CanonicalBranchKey) : Option Nat :=
  (List.range' 1 (max x.rule2.length y.rule2.length)).find? fun d =>
    compareSparseCanonicalLayers compare (x.rule2.take d) (y.rule2.take d) != .eq

private def methylChecks : IO Unit := do
  let size := 8
  let far := size+2
  for j in [1,2,3] do
    let m := methylidene size (3+j)
    let all := List.range m.atomCount
    let some x := armKey? m [0] 4 | throw (IO.userError "missing ring arm")
    let some y := armKey? m [0] far | throw (IO.userError "missing opposite ring arm")
    unless explain x y == .strict .rule2 true && massSphere x y == some j &&
      terminalMassWins m 1 2 3 && report? m all [] 0 4 far 1 == some .uniform &&
      report? m all [] 1 2 3 1 == some .uniform do throw (IO.userError s!"mass priority at sphere {j} failed")
    for swap in [false,true] do
      let g := coordinates m 4 far 2 3 swap
      let d : AlkeneEZ := if swap then .E else .Z
      unless configuration? m g 0 1 all 1 == some d && configuration? m g 1 0 all 1 == some d do
        throw (IO.userError s!"wrong all-route exocyclic geometry at sphere {j}")
  let m := methylidene size 0
  let ordinary := {m with atoms := m.atoms.set 0 carbon}
  let some x := armKey? m [0] 4 | throw (IO.userError "missing return to labelled root")
  let some y := armKey? ordinary [0] 4 | throw (IO.userError "missing reference")
  unless x.sourceOccurrences.any (fun (_,n) => n.atom == 0 && n.forcedLeaf) &&
      x.rule2 == y.rule2 &&
      report? m (List.range m.atomCount) [] 0 4 far 1 == some (.counterexample [] .tied) do
    throw (IO.userError "label visible only as a ring duplicate changed priority")
  let unknown := {m with atoms := m.atoms.set 2 {hydrogen with isotope? := some 999}}
  unless (report? unknown [] [] 1 2 3 1).isNone && (report? m [] [4] 0 4 far 1).isNone do
    throw (IO.userError "unknown mass or invalid base accepted")
  IO.println "Ring ¹³C wins at spheres I, II and III. D wins over H at the other end. All allowed histories give Z or E with the two coordinate choices. A root isotope seen only as a duplicate leaves a full tie."

private def spiroChecks : IO Unit := do
  let m := dispiro
  let pair := [0,1]
  let all := List.range m.atomCount
  for (p,q,a,c) in [(0,1,2,8),(1,0,7,13)] do
    for past in [[],[q]] do
      unless decision? m past p a c == some (.strict .rule2 true) do
        throw (IO.userError s!"unexpected paired-core priority at {p}, history {past}")
    unless report? m pair [] p a c 2 == some .uniform do throw (IO.userError "paired-core isotope refused")
    let some (.counterexample route why) := report? m all [] p a c 2
      | throw (IO.userError "expected a path outside the bond reversing the isotope result")
    unless why == .strict .rule1a false && decision? m route p a c == some why do
      throw (IO.userError s!"unreproduced reversal on route {route}: {repr why}")
    IO.println s!"Dispiro end {p}: fresh and partner-entered favor the labelled side by Rule 2; route {route} favors the opposite side by Rule 1a."
  let g := coordinates m 2 8 7 13 false
  unless configuration? m g 0 1 pair 2 == some .Z && (configuration? m g 0 1 all 2).isNone do
    throw (IO.userError "wrong route scope on the fused endocyclic axis")

#eval show IO Unit from do
  methylChecks
  spiroChecks
end ConstitutionalRoutesChecks
