import TetraStereo.Engine.RingConstitutionalRoutes

/-! A hydrocarbon cage with two interchangeable routes through its core.
Interchanging the routes reverses represented-atom distances at two returns. -/
namespace ArmPathDomain
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open RingArmPathDomain RingEndocyclicClosure

/-- Two triangles share edge 1–2. Carbon 4 is connected to 3 and sends
two equally long chains back to 1 and 2. All remaining valences carry H. -/
private def cage (length : Nat) (label : Bool) : RawMolecule := Id.run do
  let fixed : List RawBond := [⟨0,1,.single⟩,⟨0,2,.single⟩,⟨1,2,.single⟩,⟨1,3,.single⟩,
    ⟨2,3,.single⟩,⟨3,4,.single⟩]
  let chain (start target : Nat) : List RawBond :=
    (⟨4,start,.single⟩ : RawBond) :: (List.range length).map fun i =>
      ⟨start+i,if i+1 == length then target else start+i+1,.single⟩
  let atoms := List.replicate (5+2*length) (AtomSpec.aliphatic .C)
  let m : RawMolecule := {
    atoms := if label then atoms.set (5+length) {AtomSpec.aliphatic .C with isotope? := some 13} else atoms
    bonds := fixed ++ chain 5 1 ++ chain (5+length) 2 }
  return m.withExplicitHydrogens

private def pair (m : RawMolecule) (core : List Nat) (b : Nat) : IO (CanonicalBranchKey × CanonicalBranchKey) := do
  let some l := armKey? m core 5 | throw (IO.userError "left arm refused")
  let some r := armKey? m core b | throw (IO.userError "right arm refused")
  return (l,r)

private def check (m : RawMolecule) (length : Nat) (label : Bool) : IO Unit := do
  unless m.stereochemicalAdmissible? && m.valenceOK? do throw (IO.userError "invalid molecular graph")
  let b := 5+length
  let forward := [0,1,2,3,4]
  let reverseMiddle := [0,2,1,3,4]
  let (x,y) ← pair m forward b
  let (u,v) ← pair m reverseMiddle b
  let r1b := compareSparseCanonicalLayers compareRule1bRootDistance
  let cols (k : CanonicalBranchKey) := mapCanonicalAtomicLayers k.rule1a
  unless cols x == cols u && cols y == cols v && cols x == cols y do
    throw (IO.userError "Rule 1a depends on the core order or arm")
  unless r1b x.rule1b y.rule1b == .gt && r1b u.rule1b v.rule1b == .lt &&
      x.rule1b.take length == y.rule1b.take length &&
      x.rule1b[length]? != y.rule1b[length]? do throw (IO.userError "wrong first Rule 1b difference")
  unless compareArms? m 0 [1,2,3,4] 5 b == some .gt &&
      compareArms? m 0 [2,1,3,4] 5 b == some .lt do throw (IO.userError "wrong constitutional order")
  let (l,r) ← pair m [3,4] b
  unless cols l == cols r && l.rule1b == r.rule1b &&
      compareArms? m 3 [4] 5 b == some (if label then .lt else .eq) do
    throw (IO.userError "short-core isotope or complete tie control failed")
  if length == 1 then
    let allowed := [0,1,2,3]
    let left := RingConstitutionalRoutes.report? m allowed [0,1,2,3] 4 5 b 1
    let right := RingConstitutionalRoutes.report? m allowed [0,2,1,3] 4 5 b 1
    let tiedOrLighter := RingConstitutionalRoutes.report? m [3] [3] 4 5 b 1
    unless left == some .uniform && right == some (.counterexample [0,2,1,3] (.strict .rule1b false)) &&
        tiedOrLighter == some (.counterexample [3] (if label then .strict .rule2 false else .tied)) do
      throw (IO.userError s!"constitutional route witness mismatch: {repr (left,right,tiedOrLighter)}")
  for bad in [[0,1,2,0,1,3,4], [0,3,4], [m.atomCount,4]] do
    unless (armKey? m bad 5).isNone do throw (IO.userError "invalid path accepted")
  unless (armKey? m forward 3).isNone && (armKey? m forward 0).isNone do
    throw (IO.userError "a blocked atom was accepted as a real ligand")

/-- Even with the molecular graph, start atom and compared ligands fixed,
no function of the visited atom set and the final core atom gives every
successful constitutional order on this one fully hydrogenated cage. -/
theorem no_visited_set_constitutional_order :
    ¬ ∃ f : Finset Nat → Nat → Ordering, ∀ steps o,
      compareArms? (cage 1 false) 0 steps 5 6 = some o →
        f (0::steps).toFinset (steps.getLast?.getD 0) = o := by
  rintro ⟨f,works⟩
  have x := works [1,2,3,4] .gt (by decide +kernel)
  have y := works [2,1,3,4] .lt (by decide +kernel)
  have same : ([0,1,2,3,4] : List Nat).toFinset = [0,2,1,3,4].toFinset := by decide
  change f [0,1,2,3,4].toFinset 4 = .gt at x
  change f [0,2,1,3,4].toFinset 4 = .lt at y
  rw [same,y] at x
  contradiction

assert_kernel_only no_visited_set_constitutional_order

#eval show IO Unit from do
  for length in List.range' 1 6 do
    for label in [false,true] do
      let m := cage length label
      for reverseBonds in [false,true] do
        let g := if reverseBonds then {m with
          bonds := m.bonds.reverse.map fun e => {e with source := e.target,target := e.source}
          neighborOrder := (List.range m.atomCount).map fun i => (m.writtenNeighbors i).reverse} else m
        check g length label
  IO.println "24 cage presentations. Rule 1b reverses at depths 1–6. Short cores give an exact tie or a carbon-13 priority. Invalid paths refused."
end ArmPathDomain
