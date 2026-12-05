import EndocyclicAlkylTree
import EndocyclicSavedFaces

/-! Locate the actual methine and both methyl children in the three
saved isoalkyl fixtures. Replay full keys and the saved coordinates. -/
namespace EndocyclicSavedAlkylForks
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneConfiguration
open EndocyclicAlkylBranch OpeningPriorityCertificate MethyleneOpening
open private Fixture Fixture.name decode from EndocyclicSavedFaces
open private source children forwardTree from TetraStereo.Engine.RingAlkeneAuxiliary
open private stack from TetraStereo.Engine.RingRationalLigand
open private one from MethyleneOpening

private def read (f : Fixture) (r : Nat) : IO Unit := do
  let some (m,g) := decode f | throw (IO.userError "bad fixture")
  let [bond] := m.bonds.filter (fun e => e.kind == .double) | throw (IO.userError "nonunique axis")
  let p := min bond.source bond.target
  let q := max bond.source bond.target
  let some fr := frame? m p q | throw (IO.userError "missing frame")
  let left := m.atomZAt fr.val.leftOther == 6
  let (root,ring,pendant) := if left then (p,fr.val.leftRing,fr.val.leftOther) else (q,fr.val.rightRing,fr.val.rightOther)
  let some tree := RingCoreCopies.occurrenceTree? m (m.atomCount+2) (canonicalCenterRoot root) | throw (IO.userError "missing tree")
  let some arm := (children tree).find? (fun u => (source u).atom == pendant && !(source u).forcedLeaf) | throw (IO.userError "missing pendant")
  let some tip := peel? m (r-2) (forwardTree arm) | throw (IO.userError "methylene path")
  unless nuclear m 2 tip == stack 6 [shell 0,shell 0,one] do throw (IO.userError "methine environment")
  let some x := RingEndocyclicClosure.armKey? m [root] ring | throw (IO.userError "ring key")
  let some y := RingEndocyclicClosure.armKey? m [root] pendant | throw (IO.userError "pendant key")
  let cmp := compareSparseCanonicalLayers compareCIPAtomicLabel
  for d in [:r+2] do
    unless cmp (x.rule1a.take d) (y.rule1a.take d) == (if d ≤ r then .eq else .lt) do
      throw (IO.userError "fork horizon")
  let some cis := fr.val.cis? (fun i => g.positions[i]?) p q | throw (IO.userError "degenerate face")
  let descriptor := endpointRootedBond? m g p q
  unless RingEndocyclicClosure.rule1a x y == .lt && fr.val.path.length == r &&
      descriptor == some (if cis then .E else .Z) do throw (IO.userError s!"geometry or full keys {(Fixture.name f)}")
  IO.println s!"{(Fixture.name f)}\t{r}\t{r-1}\t{r+1}\t{if cis then "cis" else "trans"}\t{if descriptor == some .E then "E" else "Z"}"

#eval show IO Unit from do
  let data := include_str "random-rings/endocyclic-closure/cases.jsonl"
  let inputs := [("exocyclic-040",8),("exocyclic-042",10),("exocyclic-044",12)]
  let mut seen := []
  IO.println "fixture\tring_size\tfork_sphere\tfirst_difference\tring_face\tfresh_descriptor"
  for line in data.splitOn "\n" do
    unless line.isEmpty do
      let f ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Fixture))
      if let some (_,r) := inputs.find? (fun item => item.1 == (Fixture.name f)) then
        read f r
        seen := (Fixture.name f) :: seen
  unless seen.isPerm (inputs.map Prod.fst) do throw (IO.userError "fixture inventory")

end EndocyclicSavedAlkylForks
