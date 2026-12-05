import TetraStereo.Engine.RingDonorRoutes

/-! Signed route comparisons on archived coordinate panels and their reflections. -/
namespace DonorRoutesWitness
open TetraStereo.OneCenter TetraStereo.Engine RingDonorRoutes

private structure Sample where
  seed : Nat
  points : List (List Int)
  jmol : List String
  deriving Lean.FromJson

private structure Panel where
  name : String
  carbons : Nat
  bonds : List (List Nat)
  samples : List Sample
  deriving Lean.FromJson

private def molecule (g : Panel) (n : Nat) : RawMolecule where
  atoms := List.replicate g.carbons (.aliphatic .C) ++ List.replicate (n-g.carbons) (.aliphatic .H)
  bonds := g.bonds.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩

private def symbol : Option BlueBookP91.Descriptor → String
  | some .capitalE => "E"
  | some .capitalZ => "Z"
  | some .seqCis => "z"
  | some .seqTrans => "e"
  | none => "-"
  | some d => reprStr d

private def run : IO Unit := do
  let lines := (include_str "random-rings/alkene-auxiliaries/donor-panels.jsonl").splitOn "\n"
  let mut tested := 0
  let mut reversals := 0
  for line in lines.filter (!·.isEmpty) do
    let g ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Panel))
    if !(["four","bluebook","endo"].contains g.name) then continue
    for s in g.samples do
      let m := molecule g s.points.length
      let geom : SpatialConfiguration := ⟨s.points.map fun r => ⟨(r[0]! : Int),(r[1]! : Int),(r[2]! : Int)⟩⟩
      let mir : SpatialConfiguration := ⟨geom.positions.map CartesianPoint3.reflectX⟩
      let describe := fun (h : Bool) x => symbol (descriptorOnRoutes? m x 0 1 (if h then [1] else []) (if h then [0] else []))
      let fresh := [describe false geom,describe false mir]
      unless fresh == s.jmol do throw (IO.userError s!"{g.name} {s.seed}: fresh {fresh} vs archive {s.jmol}")
      let entered := [describe true geom,describe true mir]
      let changes := g.name == "endo" && [76191,76192,76194,76197,76198,76201,76203,76204].contains s.seed
      let expected := if changes then ["Z","Z"] else fresh
      unless entered == expected do throw (IO.userError s!"{g.name} {s.seed}: entered {entered} vs {expected}")
      tested := tested + 1
      if changes then reversals := reversals+1
      if g.name == "four" then
        let some (.donors _ _ direct) := fromGeometry? m geom 0 1 [1] | throw (IO.userError "donor result missing")
        let some (.donors _ _ reflected) := fromGeometry? m mir 0 1 [1] | throw (IO.userError "mirror missing")
        unless direct.rule == reflected.rule do throw (IO.userError "reflection changed the deciding rule")
        let expectedScore := if direct.rule == some .fixedPair then -direct.score else direct.score
        unless reflected.score == expectedScore do throw (IO.userError "incorrect reflection sign")
        if s.seed == 76190 then
          unless direct.rule == some .fixedPair && direct.score == 2 do throw (IO.userError "Rule 5 control")
        if s.seed == 76191 then
          unless direct.rule == some .likePair && direct.score == -1 do throw (IO.userError "Rule 4b control")
        if s.seed == 76193 then
          unless direct.rule == none && direct.score == 0 do throw (IO.userError "exact tie control")
        if s.seed == 76190 || s.seed == 76191 then
          unless compare? m (fun _ => none) (fun _ => none) 0 1 [1] == none do
            throw (IO.userError "missing tetrahedral hands produced a result")
      if s.seed == 76191 || (g.name == "four" && s.seed == 76190) then
        let pairs := [([],[]),([],[0]),([1],[]),([1],[0])].map fun (l,r) =>
          descriptorOnRoutes? m geom 0 1 l r
        let base := pairs.head!
        let expectedUniform := if pairs.all (· == base) then base else none
        let uniform := uniformDescriptor? m geom 0 1 [1] [0]
        unless uniform == expectedUniform do throw (IO.userError "two searches disagree with four direct pairings")
        let allAtoms := List.range m.atomCount
        let all := uniformDescriptor? m geom 0 1 allAtoms allAtoms
        unless all == uniform do throw (IO.userError "unrestricted route control changed")
        IO.println s!"{g.name} {s.seed}: four route pairs {pairs.map symbol}, axis {symbol uniform}, all atoms {symbol all}"
      if s.seed == 76191 && g.name == "endo" then
        for (p,q,a,b,freshScore,enteredScore) in
            [(0,1,2,8,(-1 : Int),(-1 : Int)),(1,0,7,13,1,-1)] do
          let freshRank := fromGeometry? m geom p q []
          let enteredRank := fromGeometry? m geom p q [q]
          unless freshRank == some (.donors a b ⟨some .likePair,freshScore⟩) &&
              enteredRank == some (.donors a b ⟨some .likePair,enteredScore⟩) do
            throw (IO.userError "endocyclic Rule 4b signed witness changed")
          IO.println s!"end {p}, arms {a}/{b}: Rule 4b fresh {freshScore}, entered {enteredScore}"
    IO.println s!"{g.name}: replayed {g.samples.length} geometries and reflections"
  unless tested == 36 && reversals == 8 do throw (IO.userError "incomplete coordinate panel")
  IO.println s!"{tested} geometries, {reversals} endocyclic E-to-Z changes on partner entry"

#eval run
end DonorRoutesWitness
