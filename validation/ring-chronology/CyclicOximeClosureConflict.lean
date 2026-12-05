import CyclicOximePendantConformers
import TetraStereo.Engine.RingOximeClosureExact

namespace CyclicOximeClosureConflict
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingAlkeneAuxiliary RingOximeClosureChoices
open CyclicOximePendantConformers (Sample molecule)
open private profiles? decideBoth? from TetraStereo.Engine.RingOximeClosureChoices
open private points labels from CyclicOximePendantConformers
open private coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary
open private side? pairing? from TetraStereo.Engine.RingMonoalkeneReport

private def descriptor : StereoOutcome → String
  | .alkene .E => "E"
  | .alkene .Z => "Z"
  | .enantiomorphicDoubleBond .seqCis => "z"
  | .enantiomorphicDoubleBond .seqTrans => "e"
  | _ => "?"

#eval show IO Unit from do
  let path := "validation/ring-chronology/random-rings/endocyclic-closure/oxime-multijunction.jsonl"
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty)
  let samples : List Sample ← lines.mapM fun row => IO.ofExcept (Lean.Json.parse row >>= Lean.fromJson?)
  let some s := samples.find? (·.name == "two-chords") | throw (IO.userError "two-chords missing")
  let m ← molecule s
  let ps ← points s
  let g := fun j => ps[j]?
  let some tree := coreTree? m 0 [(0,4)] | throw (IO.userError "source tree")
  let v := RingCoreCopies.project (RingCoreCopies.joins [(0,4)]) (RingCoreCopies.joins []) tree
  let some x := side? g 0 4 1 5 | throw (IO.userError "first face")
  let some y := side? g 0 4 3 5 | throw (IO.userError "second face")
  let some cis := pairing? x (-x) y (-y) | throw (IO.userError "indeterminate face")
  let mut bonds := []
  for a in [RingAuxiliaryClosureChoice.Metric.construction,.auxiliary] do
    for b in [RingAuxiliaryClosureChoice.Metric.construction,.auxiliary] do
      let some l := arm? m 0 1 v a | throw (IO.userError "left arm")
      let some r := arm? m 0 3 v b | throw (IO.userError "right arm")
      let some orig := RingAlkeneDonors.compareTrees? (m.atomCount+2) l r g | throw (IO.userError "comparison")
      let some refl := RingAlkeneDonors.compareTrees? (m.atomCount+2) l r (LocalizedGenericMarkedRecalculation.mirror g)
        | throw (IO.userError "mirror comparison")
      let some ob := RingOximeLikePair.measuredBond? orig refl cis | throw (IO.userError "bond")
      let some mb := RingOximeLikePair.measuredBond? refl orig cis | throw (IO.userError "mirror bond")
      let row := (descriptor ob,descriptor mb)
      bonds := bonds ++ [row]
      IO.println s!"{repr a}/{repr b}: {orig.score}/{refl.score} gives {row.1}/{row.2}"
  unless bonds.head? == some ("e","z") && bonds.getLast? == some ("e","z") &&
      bonds.contains ("E","E") && bonds.contains ("Z","Z") && s.original == ["e","S"] && s.mirror == ["z","R"] do
    throw (IO.userError s!"unexpected descriptor matrix {repr bonds}")
  let profiles (ray : Nat) := do
    let a ← arm? m 0 ray v .construction
    let b ← arm? m 0 ray v .auxiliary
    (variants a b).mapM (profiles? (m.atomCount+2) g)
  let some ls := profiles 1 | throw (IO.userError "left profiles")
  let some rs := profiles 3 | throw (IO.userError "right profiles")
  let bond (reading : Option Reading) := do
    let (a,b) ← reading
    return descriptor (← RingOximeLikePair.measuredBond? a b cis)
  let readings := ls.flatMap fun l => rs.map (decideBoth? l)
  let matrix := readings.map bond
  let diagonal := (ls.zip rs).map fun (l,r) => bond (decideBoth? l r)
  let counts := ["e","z","E","Z"].map fun label => matrix.count (some label)
  unless ls.length == 16 && rs.length == 16 && counts == [16,0,31,31] && matrix.count none == 178 do
    throw (IO.userError s!"incomplete bond matrix {counts}")
  IO.println s!"256 ordered pairs: counts [e,z,E,Z] = {counts}; withheld = {matrix.count none}; matched enumeration indices: {repr diagonal.eraseDups}"
  for reading in readings.eraseDups do
    IO.println s!"{readings.count reading} pairs: {repr reading}"
  let original := ringCyclicOximeConfiguration? m ⟨ps⟩ 0 4
  let reflected := ringCyclicOximeConfiguration? m ⟨ps.map CartesianPoint3.reflectX⟩ 4 0
  unless original.isNone && reflected.isNone do throw (IO.userError s!"unexpected public reports {labels original}/{labels reflected}")
  IO.println "Public report withheld on both geometries."
end CyclicOximeClosureConflict
