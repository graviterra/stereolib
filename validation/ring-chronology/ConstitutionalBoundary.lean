import TetraStereo.Engine.RingConstitutionalBoundary

/-! Different hidden paths in a theta graph give the same exterior keys
when both return ports retain their positions. The first bond on the
exterior path is double, so the incoming atom also has a terminal π copy. -/
namespace ConstitutionalBoundaryControls
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule
open RingConstitutionalBoundary RingEndocyclicClosure

private def route (n start : Nat) : Route := ⟨0,List.range' start n,1⟩

private def theta (n : Nat) (leak isotope : Bool) : RawMolecule := Id.run do
  let v := 2+2*n
  let path (start : Nat) : List RawBond :=
    (⟨0,start,.single⟩ : RawBond) :: (List.range n).map fun i =>
      ⟨start+i,if i+1 == n then 1 else start+i+1,.single⟩
  let atoms := List.replicate (v+3) (AtomSpec.aliphatic .C)
  let m : RawMolecule := {
    atoms := if isotope then
      let heavy := {AtomSpec.aliphatic .C with isotope? := some 13}
      (atoms.set 2 heavy).set (v+1) heavy
      else atoms
    bonds := path 2 ++ path (2+n) ++ [⟨1,v,.double⟩,⟨v,v+1,.single⟩,⟨v+1,v+2,.single⟩,
      ⟨v+2,if leak then 2 else 0,.single⟩] }
  return m.withExplicitHydrogens

private def cols (k : CanonicalBranchKey) := (mapCanonicalAtomicLayers k.rule1a,k.rule1b,k.rule2)

private def piReturn (k : CanonicalBranchKey) (port : Nat) : Option Nat := do
  let (address,_) ← k.sourceOccurrences.find? fun (path,n) =>
    path.length == 1 && n.atom == port && match n.provenance with
      | .multipleBondDuplicate _ => true
      | _ => false
  let row ← k.rule1b[1]?
  return (← row.find? (fun e => e.1 == address)).2

private def check (m : RawMolecule) (n : Nat) (leak : Bool) : IO Unit := do
  let v := 2+2*n
  let left := route n 2
  let right := route n (2+n)
  unless m.stereochemicalAdmissible? && m.valenceOK? && decide (left.Valid m v) && decide (right.Valid m v) do
    throw (IO.userError "invalid graph or core route")
  let some x := armKey? m left.atoms v | throw (IO.userError "left arm refused")
  let some y := armKey? m right.atoms v | throw (IO.userError "right arm refused")
  unless protected? m left.atoms right.atoms v == !leak &&
      protected? m right.atoms left.atoms v == !leak &&
      (cols x == cols y) == !leak do
    throw (IO.userError "wrong boundary certificate or constitutional columns")
  unless piReturn x 1 == some (n+1) && piReturn y 1 == some (n+1) do
    throw (IO.userError "the incoming bond lost its represented π copy")
  unless leak do
    let some h := (m.writtenNeighbors v).find? (fun a => m.atomZAt a == 1)
      | throw (IO.userError "missing alkene hydrogen")
    for a in [v+1,h] do
      unless protected? m (left.atoms++[v]) (right.atoms++[v]) a do
        throw (IO.userError "one alkene-end ligand was exposed")
    for r in [left,right] do
      unless RingArmPathDomain.compareArms? m r.root (r.middle++[r.last,v]) (v+1) h == some .gt do
        throw (IO.userError "the alkene-end priority changed with the internal route")
    let expected : Ordering := if (m.atoms[2]?.bind (·.isotope?)).isSome then .gt else .eq
    unless RingArmPathDomain.compareArms? m v [1] (2+n-1) (2+2*n-1) == some expected do
      throw (IO.userError "the opposite alkene end lost its isotope or symmetry")
  unless !(protected? m left.atoms [2+n+n-1,1] v) do
    throw (IO.userError "a changed position of the incoming atom was missed")

private def pentane : RawMolecule := ({ atoms := List.replicate 5 (AtomSpec.aliphatic .C)
                                        bonds := (List.range 4).map fun i => ⟨i,i+1,.single⟩
                                      } : RawMolecule).withExplicitHydrogens

/-- Equal columns can also arise by symmetry when the boundary test fails. -/
private def coincident : Bool := (do
  let x ← armKey? pentane [0,1] 2
  let y ← armKey? pentane [4,3] 2
  return !protected? pentane [0,1] [4,3] 2 && cols x == cols y).getD false

theorem different_hidden_atoms :
    protected? (theta 1 false true) [0,2,1] [0,3,1] 4 = true ∧
      protected? (theta 1 true true) [0,2,1] [0,3,1] 4 = false := by decide +kernel

theorem symmetry_outside_criterion : coincident = true := by decide +kernel
assert_kernel_only different_hidden_atoms
assert_kernel_only symmetry_outside_criterion

#eval show IO Unit from do
  for n in List.range' 1 6 do
    for leak in [false,true] do
      for isotope in [false,true] do
        let m := theta n leak isotope
        for rev in [false,true] do
          let g := if rev then {m with
            bonds := m.bonds.reverse.map fun e => {e with source := e.target,target := e.source}
            neighborOrder := (List.range m.atomCount).map fun i => (m.writtenNeighbors i).reverse} else m
          check g n leak
  unless coincident do throw (IO.userError "equal-column control failed")
  IO.println "48 presentations. Protected routes agree on all three columns. Exposing a hidden atom breaks agreement. All incoming pi copies retained their represented positions. Pentane ties outside the criterion."
end ConstitutionalBoundaryControls
