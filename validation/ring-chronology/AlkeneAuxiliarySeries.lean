import TetraStereo.Engine.RingAlkeneAuxiliary

/-! Test the distance of the first Rule 3 difference as the two equivalent
bridges and the path containing the two endocyclic alkenes vary in length. -/
namespace AlkeneAuxiliarySeries
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary

private def bridge (first count : Nat) (outer : Bool) : List RawBond :=
  let path := 0 :: List.range' first count ++ [1]
  (path.zip path.tail).map fun (p,q) =>
    ⟨p,q,if outer && (p == 0 || q == 1) then .double else .single⟩

private def molecule (equalLength thirdLength : Nat) : RawMolecule :=
  let third := 2+2*equalLength
  let m : RawMolecule := {
    atoms := List.replicate (third+thirdLength) (.aliphatic .C)
    bonds := bridge 2 equalLength false ++ bridge (2+equalLength) equalLength false ++
      bridge third thirdLength true}
  m.withExplicitHydrogens

/-- Select a bit by physical ligand IDs in either orientation of the
written double bond. Hydrogen completion can change the first written
ligand at an endpoint. -/
private def bit? (f : RingAlkeneAuxiliary.Frame) (p q near far : Nat) (paired : Bool) : Option Bool := do
  if f.p == p && f.q == q then return paired == ((f.a == near) == (f.x == far))
  if f.p == q && f.q == p then return paired == ((f.x == near) == (f.a == far))
  none

private def checkEnd (m : RawMolecule) (bits : Readings) (bridgehead partner senior d : Nat)
    (expected : AlkeneEZ) : Bool := Id.run do
  let some report := fromReadings? m bits bridgehead partner | return false
  let (near,far) := if bridgehead < partner then (report.left,report.right) else (report.right,report.left)
  return report.ez == expected && near.rule3Sphere == some d && near.senior == senior && far.rule3Sphere.isNone

private def check (m : RawMolecule) (id : Nat → Nat) (k h : Nat) (x y : Bool) : Bool := Id.run do
  let third := 2+2*k
  let bits := (frames m).map fun f => (f, (bit? f (id 0) (id third) (id 2) (id (third+1)) x).orElse
    (fun _ => bit? f (id 1) (id (third+h-1)) (id (k+1)) (id (third+h-2)) y))
  let expected := if x == y then AlkeneEZ.Z else .E
  return checkEnd m bits (id 0) (id third) (id (if y then 2 else k+2)) (k+2) expected &&
    checkEnd m bits (id 1) (id (third+h-1)) (id (if x then k+1 else 2*k+1)) (k+2) expected

def replay : IO Unit := do
  let mut n := 0
  for k in List.range' 1 8 do
    for h in [3,6,9] do
      let m := molecule k h
      let rev := fun i => m.atomCount-1-i
      let reversed : RawMolecule := { atoms := m.atoms.reverse
                                      bonds := m.bonds.reverse.map fun e => ⟨rev e.target,rev e.source,e.kind⟩ }
      for x in [false,true] do
        for y in [false,true] do
          unless check m id k h x y && check reversed rev k h x y do
            throw (IO.userError s!"failed bridge lengths {k}/{k}/{h}, geometry {x}/{y}")
          n := n + 4
  IO.println s!"{n} bond readings on 24 graphs across both numberings"

end AlkeneAuxiliarySeries
def main : IO Unit := AlkeneAuxiliarySeries.replay
