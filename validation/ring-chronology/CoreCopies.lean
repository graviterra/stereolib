import TetraStereo.Engine.RingCoreDirection
import TetraStereo.OneCenter.IUPACNext54P93ResidualReviewedSemantics

/-! Copy sensitivity on actual molecular occurrences and stereochemistry on
maximal carbon axes. Coordinates specify idealized terminal frames. -/
namespace CoreCopiesWitness
open TetraStereo.OneCenter TetraStereo.Engine
open RingAlkeneAuxiliary (coreRayComparison? invariantCoreRay?)
open RingCoreCopies (cumuleneFromRaw?)
open private RingAlkeneAuxiliary.donorAxisReading? from TetraStereo.Engine.RingAlkeneAuxiliary
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def graph (atoms : List Element) (singles doubles : List (Nat × Nat)) : RawMolecule :=
  RawMolecule.withExplicitHydrogens {
    atoms := atoms.map .aliphatic
    bonds := (singles.map fun (a,b) => ⟨a,b,.single⟩) ++ (doubles.map fun (a,b) => ⟨a,b,.double⟩) }

open private RingAlkeneAuxiliary.coreTree? from TetraStereo.Engine.RingAlkeneAuxiliary

/-- Cyclopropane has three scaffold bonds and two directions for closure, but no
removable pi copies. The actual public ray audit takes the zero-switch branch. -/
theorem cyclopropane_no_switches :
    let core := [(0,1),(1,2),(2,0)]
    let m := graph [.C,.C,.C] core []
    (RingAlkeneAuxiliary.coreTree? m 0 core).map (RingCoreCopies.removableBonds core) = some [] ∧
      invariantCoreRay? m 0 [] 1 2 core = some .eq := by decide +kernel

private def triene := graph (List.replicate 6 .C) [(0,1),(4,5)] [(1,2),(2,3),(3,4)]
private def allene := graph [.Cl,.C,.C,.C,.Cl] [(0,1),(3,4)] [(1,2),(2,3)]
private def cyclicAllene := graph (List.replicate 9 .C)
  [(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,0)] [(0,1),(1,2)]

/-- Blue Book P-93.4.1 gives R/S outer carbons and r/s at C-3. With C-2
as construction focus, C-3's incoming C-2 and outgoing C-4 tie on Rule 1a. -/
private def acid := graph ([.C,.C,.C,.C,.C,.Cl,.Cl,.Cl,.O,.O,.O,.O])
  [(0,1),(1,2),(2,3),(3,4),(1,5),(2,6),(3,7),(0,8),(4,10)] [(0,9),(4,11)]

theorem tetrahedral_back_tie : invariantCoreRay? acid 1 [2] 1 3 [] = some .eq := by decide +kernel

private def four := graph (List.replicate 12 .C)
  [(1,2),(0,3),(3,4),(4,5),(5,6),(6,7),(7,0),(3,8),(4,9),(6,10),(7,11)] [(0,1)]

theorem sensitive_alkene :
    coreRayComparison? four 0 [3] 0 4 [(0,1)] [] = some .gt ∧
    coreRayComparison? four 0 [3] 0 4 [(0,1)] [(0,1)] = some .lt ∧
    invariantCoreRay? four 0 [3] 0 4 [(0,1)] = none := by decide +kernel

private def hAt (m : RawMolecule) (a : Nat) :=
  ((m.writtenNeighbors a).find? fun b => m.atomZAt b == 1).getD m.atomCount

/-- View down the negative z axis. Front high lies to the right. Back high
lies either to the right (same side), to the left, or up/down for an axis.
Only the six terminal positions enter the geometric comparison. -/
private def frame (m : RawMolecule) (p q a x : Nat) (dx dy : Int) : SpatialConfiguration :=
  let rows : List (Nat × CartesianPoint3) := [(p,⟨0,0,0⟩),(q,⟨0,0,-3⟩),
    (a,⟨1,0,1⟩),(hAt m p,⟨-1,0,1⟩),(x,⟨dx,dy,-4⟩),(hAt m q,⟨-dx,-dy,-4⟩)]
  ⟨(List.range m.atomCount).map fun i => (rows.lookup i).getD ⟨0,0,-1⟩⟩

theorem bluebook_triene :
    cumuleneFromRaw? triene (frame triene 1 4 0 5 1 0) 1 4 = some (.alkene .Z) ∧
    cumuleneFromRaw? triene (frame triene 1 4 0 5 (-1) 0) 1 4 = some (.alkene .E) := by decide +kernel

/-- The strict triene has one physical interior bond, even though its
constitutional ranking requires no copy-policy search. The terminal bond
and a repeated selection are rejected. -/
theorem strict_triene_interior_replay :
    let query := RingAlkeneAuxiliary.cumuleneInteriorChoice? triene (frame triene 1 4 0 5 1 0) 1 4
    query [] = some .capitalZ ∧ query [(2,3)] = some .capitalZ ∧
      query [(1,2)] = none ∧ query [(2,3),(2,3)] = none := by decide +kernel

/-- The physical interior of a constitutionally fixed axis has zero nonconstant
coefficients. An invalid face and a valid zero coefficient remain distinguishable. -/
theorem strict_triene_interaction :
    let query := RingAlkeneAuxiliary.cumuleneInteriorInteraction? triene (frame triene 1 4 0 5 1 0) 1 4
    query [] (some .capitalZ) = some true ∧ query [(2,3)] (some .capitalZ) = some false ∧
      query [(2,3)] none = some false ∧ query [(1,2)] none = none := by decide +kernel

theorem bluebook_allene :
    cumuleneFromRaw? allene (frame allene 1 3 0 4 0 1) 1 3 = some (.axial .Ra) ∧
    cumuleneFromRaw? allene (frame allene 1 3 0 4 0 (-1)) 1 3 = some (.axial .Sa) := by decide +kernel

theorem cyclic_allene :
    cumuleneFromRaw? cyclicAllene (frame cyclicAllene 0 2 8 3 0 1) 0 2 = some (.axial .Ra) ∧
    cumuleneFromRaw? cyclicAllene (frame cyclicAllene 0 2 8 3 0 (-1)) 0 2 = some (.axial .Sa) ∧
    cumuleneFromRaw? cyclicAllene (frame cyclicAllene 0 2 8 3 1 0) 0 2 = none := by decide +kernel

theorem terminal_comparisons :
    invariantCoreRay? cyclicAllene 0 [] 8 (hAt cyclicAllene 0) [(0,1),(1,2)] = some .gt ∧
    invariantCoreRay? triene 4 [] 5 (hAt triene 4) [(1,2),(2,3),(3,4)] = some .gt := by decide +kernel

/-- At the middle carbon of the cyclic allene, the two uniform policies
agree. Keeping just one of the two core pi pairs breaks the symmetry. -/
theorem mixed_axis_choices :
    let core := [(0,1),(1,2)]
    let read := coreRayComparison? cyclicAllene 1 [] 0 2 core
    read [] = some .eq ∧ read core = some .eq ∧
    read [(0,1)] = some .lt ∧ read [(1,2)] = some .gt ∧
    invariantCoreRay? cyclicAllene 1 [] 0 2 core = none := by decide +kernel

/-- The brominated lower deck of the IUPAC [2.2]paracyclophane drawing.
0 is the pilot, 1 and 5 are its two in-plane references; 12--13 is the
right ethylene bridge. Shift both Kekulé drawings as a representation control. -/
private def cyclophane (shift : Bool) : RawMolecule :=
  let altA := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11)]
  let altB := [(1,2),(3,4),(5,0),(7,8),(9,10),(11,6)]
  graph (List.replicate 16 .C ++ [.Br])
    ([(0,12),(12,13),(13,6),(3,14),(14,15),(15,9),(1,16)] ++ (if shift then altA else altB))
    (if shift then altB else altA)

private def deck := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]

private def planeReading (shift : Bool) (chosen : RingCoreCopies.Edges) : Option PlanarDescriptor := do
  let rank ← coreRayComparison? (cyclophane shift) 0 [] 1 5 deck chosen
  let a : CartesianPoint3 := ⟨-1,-1,0⟩
  let b : CartesianPoint3 := ⟨-1,1,0⟩
  let y : CartesianPoint3 := ⟨1,0,0⟩
  let z : CartesianPoint3 := ⟨1,0,1⟩
  match rank with
  | .gt => planarDescriptorOfDerivedTetrahedron? a b y z
  | .lt => planarDescriptorOfDerivedTetrahedron? b a y z
  | .eq => none

/-- Given the asserted molecular comparison, the four-point drawing has
the published Sp descriptor. The executable replay obtains that comparison
from the full graph for every subset of internal bonds in both Kekulé forms. -/
theorem cyclophane_sp (shift : Bool) (chosen : RingCoreCopies.Edges)
    (rank : coreRayComparison? (cyclophane shift) 0 [] 1 5 deck chosen = some .gt) :
    planeReading shift chosen = some .Sp := by
  simp only [planeReading,rank,Option.bind_some,Option.bind_eq_bind]
  decide +kernel

private def planeFrame : IndexedPlanarDerivedTetrahedronObservation :=
  ⟨[0,1,2,3,4,5,12],0,1,5,12,13,true,true⟩

private def phaneCoordinates (m : RawMolecule) (reflected : Bool) : SpatialConfiguration :=
  let lower : List CartesianPoint3 := [⟨0,0,0⟩,⟨-1,-1,0⟩,⟨-2,-1,0⟩,⟨-3,0,0⟩,⟨-2,1,0⟩,⟨-1,1,0⟩]
  let upper := lower.map fun p => {p with z := 2}
  let frame := lower ++ upper ++ [⟨1,0,0⟩,⟨1,0,1⟩,⟨-4,0,0⟩,⟨-4,0,1⟩,⟨-1,-2,0⟩]
  let pts := frame ++ List.replicate (m.atomCount-frame.length) ⟨0,0,0⟩
  ⟨if reflected then pts.map CartesianPoint3.reflectX else pts⟩

def replayPlanes : IO Unit := do
  for shift in [false,true] do
    let m := cyclophane shift
    for mirror in [false,true] do
      let g := phaneCoordinates m mirror
      let wanted := some (StereoOutcome.planar (if mirror then .Rp else .Sp))
      unless RingAlkeneAuxiliary.invariantPlaneFromRaw? m g planeFrame == wanted do
        throw (IO.userError s!"cyclophane assignment failed: Kekulé shift={shift}, reflection={mirror}")
    let flat := phaneCoordinates m false
    unless (RingAlkeneAuxiliary.invariantPlaneFromRaw? m flat {planeFrame with torsionRestricted := false}).isNone do
      throw (IO.userError "missing torsion restriction accepted")
  IO.println "Cyclophane: Sp/Rp in both Kekulé forms; unconfirmed torsion refused."

/-- The exact P-92 helical calculation for a supplied physical frame
carries no copy dependence when the physical references are fixed. -/
theorem helix_fixed (edges : RingCoreCopies.Edges) (front back a b : CartesianPoint3) :
    RingCoreCopies.consensus? edges (fun _ => helicalDescriptorOfSpatialReferences? front back a b) =
      helicalDescriptorOfSpatialReferences? front back a b := RingCoreCopies.fixed_reading ..

/-- Six-coordinate SBrClF₄. Both trans arrangements have the same
constitutional ligand priorities 1,2,3,3,3,3. -/
private def sulfur : RawMolecule := {
  atoms := [.S,.Br,.Cl,.F,.F,.F,.F].map AtomSpec.aliphatic
  bonds := (List.range 6).map fun i => ⟨0,i+1,.single⟩ }

theorem octahedral_rays :
    invariantCoreRay? sulfur 0 [] 1 2 [] = some .gt ∧
    invariantCoreRay? sulfur 0 [] 2 3 [] = some .gt ∧
    invariantCoreRay? sulfur 0 [] 3 6 [] = some .eq := by decide +kernel

/-- The three ligand classes of SBrClF₄ are represented by Br, Cl and F.
In each case the priority number is one plus the number of strictly senior
classes. The position order describes the three physical trans pairs. -/
private def sulfurFrame? (positions : List Nat) : Option IUPACNormativeProvision.P93PositionPriorityFrame := do
  guard (positions.length == 6 && [1,2,3,4,5,6].all positions.contains)
  let assignments ← positions.mapM fun i => do
    let ranks ← [1,2,3].mapM fun j =>
      if j == i then some Ordering.eq else invariantCoreRay? sulfur 0 [] j i []
    return (i, ({number := 1 + ranks.count .gt} : BlueBookP93.PriorityNumber))
  return ⟨positions,assignments⟩

private def sulfurIndex? (positions : List Nat) := do
  let frame ← sulfurFrame? positions
  let [pair] := IUPACNormativeProvision.P93RelativeIndexConstruction.octahedron.index frame | none
  return pair.map BlueBookP93.PriorityNumber.number

theorem sulfur_trans_cis :
    sulfurIndex? [1,2,3,4,5,6] = some [2,3] ∧
    sulfurIndex? [1,3,2,4,5,6] = some [3,3] := by decide +kernel

/-- Vary the number of cumulated bonds independently of their configuration. -/
def replayChains : IO Unit := do
  for k in List.range' 2 15 do
    let p := 1
    let q := k+1
    let m := graph (List.replicate (k+3) .C) [(0,p),(q,q+1)]
      ((List.range' p k).map fun a => (a,a+1))
    for flip in [false,true] do
      let sign : Int := if flip then -1 else 1
      let axial := k % 2 == 0
      let g := frame m p q 0 (q+1) (if axial then 0 else sign) (if axial then sign else 0)
      let expected : StereoOutcome := if axial then .axial (if flip then .Sa else .Ra)
        else .alkene (if flip then .E else .Z)
      unless cumuleneFromRaw? m g p q == some expected && cumuleneFromRaw? m g q p == some expected do
        throw (IO.userError s!"cumulene with {k} double bonds failed")
  IO.println "15 maximal cumulenes, two terminal geometries and both endpoint orders (60 readings)."

private def secButylAxis (k : Nat) : RawMolecule :=
  let ends := [k+2,k+6].flatMap fun s => [(0,s),(s,s+1),(s,s+2),(s+2,s+3)]
  graph (List.replicate (k+10) .C) ([(k,k+1)] ++ ends)
    ((List.range k).map fun i => (i,i+1))

private def ringAxis (k : Nat) : RawMolecule :=
  let ring := [0] ++ List.range' (k+2) 5 ++ [0]
  let marks := [k+2,k+3,k+5,k+6].zip (List.range' (k+7) 4)
  graph (List.replicate (k+11) .C) ([(k,k+1)] ++ ring.zip ring.tail ++ marks)
    ((List.range k).map fun i => (i,i+1))

/-- At the first ring donor of the allene, the proximal terminal C=C pair
alone decides whether the incoming or continuing ring ligand ranks higher. -/
theorem cyclic_donor_order :
    let read := coreRayComparison? (ringAxis 2) 0 [4] 0 5 [(0,1),(1,2)]
    read [] = some .gt ∧ read [(1,2)] = some .gt ∧
    read [(0,1)] = some .lt ∧ read [(0,1),(1,2)] = some .lt := by decide +kernel

private def symbol : Option BlueBookP91.Descriptor → String
  | some .capitalM => "M"
  | some .capitalP => "P"
  | some .lowercaseM => "m"
  | some .lowercaseP => "p"
  | some .capitalE => "E"
  | some .capitalZ => "Z"
  | some .seqCis => "z"
  | some .seqTrans => "e"
  | none => "-"
  | some other => reprStr other

private def opposite : String → String
  | "M" => "P" | "P" => "M" | "m" => "p" | "p" => "m"
  | "E" => "Z" | "Z" => "E" | "z" => "e" | "e" => "z" | s => s

private structure Conformer where
  name : String
  seed : Nat
  points : List (List Int)
  labels : List String
  deriving Lean.FromJson

elab "ringAxisGeometry%" : term => do
  let data := include_str "random-rings/alkene-auxiliaries/cumulene-panels.jsonl"
  for line in data.splitOn "\n" do
    if !line.isEmpty then
      let .ok row := Lean.Json.parse line >>= Lean.fromJson? (α := Conformer) | throwError "bad table"
      if row.name == "ringaxial" && row.seed == 93881 then return Lean.toExpr row.points
  throwError "missing ring allene"

private def savedAxisGeometry : SpatialConfiguration :=
  let rows : List (List Int) := ringAxisGeometry%
  ⟨rows.map fun p => ⟨(p[0]! : Int),(p[1]! : Int),(p[2]! : Int)⟩⟩

theorem saved_axis_m :
    RingAlkeneAuxiliary.cumuleneDescriptorFromRaw? (ringAxis 2) savedAxisGeometry 0 2 =
      some .lowercaseM := by decide +kernel

theorem saved_axis_keep_p :
    RingAlkeneAuxiliary.donorAxisReading? (ringAxis 2) savedAxisGeometry [0,1,2] [(0,1),(1,2)] [] =
      some .lowercaseP := by decide +kernel

def replayConformers : IO Unit := do
  let rows := (include_str "random-rings/alkene-auxiliaries/cumulene-panels.jsonl").splitOn "\n"
  let mut ids := []
  for row in rows.filter (!·.isEmpty) do
    let c ← IO.ofExcept (Lean.Json.parse row >>= Lean.fromJson? (α := Conformer))
    let (m,p,q) ← match c.name with
      | "allene" => pure (allene,1,3)
      | "triene" => pure (triene,1,4)
      | "cyclic" => pure (cyclicAllene,0,2)
      | "donoraxial" => pure (secButylAxis 2,0,2)
      | "donorplanar" => pure (secButylAxis 3,0,3)
      | "ringaxial" => pure (ringAxis 2,0,2)
      | "ringplanar" => pure (ringAxis 3,0,3)
      | _ => throw (IO.userError s!"unknown conformer {c.name}")
    let pts ← c.points.mapM fun row => do
      let [x,y,z] := row | throw (IO.userError "bad Cartesian triple")
      pure (⟨x,y,z⟩ : CartesianPoint3)
    for mirror in [false,true] do
      let g := if mirror then pts.map CartesianPoint3.reflectX else pts
      let label := symbol (RingAlkeneAuxiliary.cumuleneDescriptorFromRaw? m ⟨g⟩ p q)
      let certified := symbol (RingAlkeneAuxiliary.invariantCumuleneFromRaw? m ⟨g⟩ p q)
      unless certified == (if c.name.startsWith "ring" then "-" else label) do
        throw (IO.userError s!"unexpected copy sensitivity on {c.name} {c.seed}")
      unless c.labels[mirror.toNat]? == some label do
        throw (IO.userError s!"{c.name} {c.seed} mirror={mirror} gave {label}")
      if c.name.startsWith "ring" then
        let some chain := m.extendedDoubleBondChains.head? | throw (IO.userError "missing axis")
        let core := chain.zip chain.tail
        for chosen in core.sublists do
          let observed := symbol (RingAlkeneAuxiliary.donorAxisReading? m ⟨g⟩ chain core chosen)
          let wanted := if RingCoreCopies.joins chosen 0 1 then label else opposite label
          unless observed == wanted do
            throw (IO.userError s!"terminal-edge test failed on {c.name} {c.seed} {mirror} {repr chosen}")
    ids := ids ++ [(c.name,c.seed)]
  let expected := ([("allene",91617),("triene",91617),("cyclic",91617),
    ("donoraxial",92771),("donorplanar",92771)] : List (String × Nat)).flatMap fun (s,start) =>
      (List.range' start 4).map fun i => (s,i)
  let rings := ["ringaxial","ringplanar"].flatMap fun s => (List.range' 93881 16).map fun i => (s,i)
  unless ids == expected ++ rings do throw (IO.userError "incomplete conformer set")
  IO.println "52 ETKDG coordinate tables and their mirrors: 104 Jmol readings."

end CoreCopiesWitness
assert_kernel_only CoreCopiesWitness.cyclopropane_no_switches
assert_kernel_only TetraStereo.Engine.RingCoreCopies.project_restrict
assert_kernel_only TetraStereo.Engine.RingCoreCopies.projectionConsensus_iff
assert_kernel_only CoreCopiesWitness.tetrahedral_back_tie
assert_kernel_only TetraStereo.Engine.RingAlkeneAuxiliary.invariantCoreRay_iff
assert_kernel_only CoreCopiesWitness.saved_axis_m
assert_kernel_only CoreCopiesWitness.saved_axis_keep_p
assert_kernel_only CoreCopiesWitness.sulfur_trans_cis
assert_kernel_only CoreCopiesWitness.cyclic_donor_order
assert_kernel_only CoreCopiesWitness.sensitive_alkene
assert_kernel_only CoreCopiesWitness.strict_triene_interior_replay
assert_kernel_only CoreCopiesWitness.bluebook_triene
assert_kernel_only CoreCopiesWitness.bluebook_allene
assert_kernel_only CoreCopiesWitness.cyclic_allene
assert_kernel_only CoreCopiesWitness.terminal_comparisons
assert_kernel_only CoreCopiesWitness.mixed_axis_choices
assert_kernel_only CoreCopiesWitness.octahedral_rays
assert_kernel_only CoreCopiesWitness.helix_fixed
assert_kernel_only CoreCopiesWitness.cyclophane_sp

def main : IO Unit := do
  CoreCopiesWitness.replayPlanes
  CoreCopiesWitness.replayChains
  CoreCopiesWitness.replayConformers
assert_kernel_only CoreCopiesWitness.strict_triene_interaction
