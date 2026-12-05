import FusedVacancyWeights

namespace IndenylVacancyReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine FusedVacancyWeights

private abbrev Form := Nat × List Edge

private def forms := (census indenyl 9).zipIdx.flatMap fun (ds,v) => ds.map (v,·)

/-- The central carbinol (9) has two indenyl ligands, attached at local sites 1 and 2. -/
private def molecule (l r : Form) (rev : Bool) : RawMolecule := Id.run do
  let atoms (attachment : Nat) (f : Form) := (List.range 9).map fun v =>
    if v == f.1 then
      let degree := indenyl.countP fun (a,b) => a == v || b == v
      ({element := .C, charge := -1,
        explicitHydrogens? := some (3 - (degree + (if attachment == v then 1 else 0)))} : AtomSpec)
    else .aliphatic .C
  let bonds (offset : Nat) (f : Form) : List RawBond := indenyl.map fun (a,b) =>
    (⟨a+offset,b+offset,if containsUndirectedEdge f.2 a b then .double else .single⟩ : RawBond)
  let bs : List RawBond := bonds 0 l ++ bonds 10 r ++ [⟨1,9,.single⟩,⟨9,12,.single⟩,⟨9,19,.single⟩]
  let m : RawMolecule := { atoms := atoms 1 l ++ [.aliphatic .C] ++ atoms 2 r ++ [.aliphatic .O],
                            bonds := if rev then bs.reverse.map (fun b => ⟨b.target,b.source,b.kind⟩) else bs }
  return m.withExplicitHydrogens

private def drawing (m : RawMolecule) (h : Nat) (mirror : Bool) (i : Nat) : Option CartesianPoint3 := do
  guard (i < m.atomCount)
  let p : CartesianPoint3 := if i == 1 then ⟨-2,-1,0⟩ else if i == 12 then ⟨2,-1,0⟩
    else if i == 19 then ⟨1,1,1⟩ else if i == h then ⟨-1,1,-1⟩ else ⟨0,0,0⟩
  return if mirror then p.reflectX else p

/-- Restricted to this fixture. Only π copies (and the missing copy at
the real vacancy) read the experimental weight. Other entries use the engine. -/
private def arm? (m : RawMolecule) (z : Nat → ℚ) (a : Nat) := do
  let root ← RingChemicalPriority.occurrence? m [9,a]
  let read (n : CanonicalBranchNode) : Option ℚ := do
    guard (Rule1bRepresentedProfileFidelity.representedRule1bObservation n).isSome
    match n.provenance with
    | .multipleBondDuplicate _ => return z n.parent
    | _ => return canonicalLabelValue (← m.canonicalRule1aLabelAuthoritative? n)
  let extra (n : CanonicalBranchNode) : List RingRationalLigand.Table :=
    if !n.forcedLeaf && (m.atomAt? n.atom).any (fun (spec : AtomSpec) => spec.charge == -1) then [[[([],z n.atom)]]] else []
  RingCompleteAtomicRows.rowsAugmented? m read extra (m.atomCount+1) root

private inductive Weighting where
  | sites | forms | benzenoid
  deriving BEq, Repr

private def check (l r : Form) (rev : Bool) (weights retained : List Nat) : IO Unit := do
  let m := molecule l r rev
  unless m.valenceOK? && m.stereochemicalAdmissible? && m.localizedMancudeEdges.length == 20 do
    throw (IO.userError s!"molecular graph rejected: {l.1} {r.1} {m.localizedMancudeEdges.length}")
  let [h] := (((m.writtenNeighbors 9).erase 1).erase 12).erase 19 | throw (IO.userError "missing central H")
  for rule in [Weighting.sites,.forms,.benzenoid] do
    let leftWins := rule == .sites
    let ws := if rule == .benzenoid then retained else weights
    let z (v : Nat) := if leftWins then label (1/9) else
      label ((ws.getD (if v < 9 then v else v-10) 0 : ℚ) / ws.sum)
    let ns := m.writtenNeighbors 9
    let some tables := ns.mapM (fun a => do return (a,← arm? m z a)) | throw (IO.userError "incomplete rows")
    let some left := tables.lookup 1 | throw (IO.userError "missing left")
    let some right := tables.lookup 12 | throw (IO.userError "missing right")
    let decision := RingAlkeneSphereAudit.scan left right
    let sorted := tables.mergeSort fun a b => (RingRationalLigand.compareTable a.2 b.2).isGE
    let ids := sorted.map Prod.fst
    let orig := RingDonorGeometry.stableHand? m (drawing m h false) 0 ids
    let mirror := RingDonorGeometry.stableHand? m (drawing m h true) 0 ids
    unless decision == (if leftWins then .first 2 true else .first 1 false) &&
        ((sorted.zip sorted.tail).all fun (a,b) => RingRationalLigand.compareTable a.2 b.2 == .gt) &&
        ids == (if leftWins then [19,1,12,h] else [19,12,1,h]) &&
        orig == some (if leftWins then .S else .R) && mirror == some (if leftWins then .R else .S) do
      throw (IO.userError s!"weighting {repr rule}, vacancies {l.1} {r.1}: {repr decision}, {repr ids}, {repr orig}, {repr mirror}")

#eval show IO Unit from do
  let weights := (census indenyl 9).map List.length
  let fs := forms
  unless fs.length == 11 do throw (IO.userError "expected eleven near-perfect matchings")
  let retained := retainedIndenylCounts
  for l in fs do
    for r in fs do
      for rev in [false,true] do check l r rev weights retained
  IO.println "121 pairs of Kekulé drawings in both bond orders. Equal vacancy sites: left wins at III, S (mirror R). Whole forms and 1966 benzenoid retention: right wins at II, R (mirror S)."

end IndenylVacancyReplay
