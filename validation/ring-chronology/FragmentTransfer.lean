import TetraStereo.Engine.RingFragmentTransfer

/-! Preserve physical indices of the ring and its hydrogens while growing an
external chain. Independently rebuild both full keys to audit each certificate. -/
namespace FragmentTransfer
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingFragmentTransfer

private inductive Shape | alkene | fused | spiro | cumulene | saturated
  deriving DecidableEq, Repr

private def molecule (shape : Shape) (length : Nat) : Option (RawMolecule × Nat) := do
  let cycle := (List.range 8).map fun i =>
    (⟨i,(i+1)%8,if (i == 0 && shape != .saturated) || (i == 1 && shape == .cumulene)
      then .double else .single⟩ : RawBond)
  let extra : List RawBond := match shape with
    | .fused => [⟨2,8,.single⟩,⟨8,9,.single⟩,⟨9,3,.single⟩]
    | .spiro => [⟨4,8,.single⟩,⟨8,9,.single⟩,⟨9,4,.single⟩]
    | _ => []
  let side := if extra.isEmpty then 8 else 10
  let raw : RawMolecule := { atoms := List.replicate (side+1) (.aliphatic .C)
                             bonds := cycle ++ extra ++ [⟨0,side,.single⟩] }
  let mut m := raw.withExplicitHydrogens
  let mut last := side
  for _ in List.range (length-1) do
    let h ← (m.writtenNeighbors last).find? (fun i => (m.atoms[i]?).map (·.element) == some .H)
    m := {m with atoms := m.atoms.set h (.aliphatic .C)}
    m := m.withExplicitHydrogens
    last := h
  guard m.stereochemicalAdmissible?
  guard (m.atoms.zipIdx.all fun (a,i) => m.incidentBondOrderSum i == (if a.element == .H then 1 else 4))
  return (m, side)

private def runCase (name : String) (m t : RawMolecule) (p v : Nat) (leading : List Nat)
    (expectCopy : Bool) (expectedChange : Option String := none) : IO Unit := do
  let route := leading ++ [p]
  let some x := RingEndocyclicClosure.armKey? m route v | throw (IO.userError s!"source failed: {name}")
  let some y := RingEndocyclicClosure.armKey? t route v | throw (IO.userError s!"target failed: {name}")
  let certified := (sharedArm? m t leading p v).map Subtype.val
  let change := if RingEndocyclicClosure.rule1a x y != .eq then "1a" else if x.rule1b != y.rule1b then "1b"
    else if x.rule2 != y.rule2 then "2" else "none"
  unless certified.isSome == expectCopy && (if expectCopy then certified == some x && x == y else true) &&
      expectedChange.all (· == change) do throw (IO.userError s!"unexpected {name}, certified {certified.isSome}, {change}")
  IO.println (String.intercalate "\t" [name,toString m.atomCount,toString t.atomCount,
    toString p,toString v,toString leading,toString certified.isSome,change])

private def transfer? (decyl octyl : RawMolecule) (side : Nat) (prior : List Nat) :
    Option (PLift (RingEndocyclicClosure.Senior octyl (prior ++ [0]) 7 side)) := do
  let shared ← sharedArm? decyl octyl prior 0 7
  let ref ← (RingEndocyclicClosure.armKey? decyl (prior ++ [0]) side).attach
  let test ← (RingEndocyclicClosure.armKey? octyl (prior ++ [0]) side).attach
  if h : (RingEndocyclicClosure.rule1a shared.val ref.val).isGE then
    if d : RingEndocyclicClosure.rule1a ref.val test.val = .gt then
      return ⟨senior_from_reference shared ref test h d⟩
    else none
  else none

def replay : IO Unit := do
  IO.println "scaffold_or_control\tsource_atoms\ttarget_atoms\tattachment\tligand\tprior_atoms\tcertified\tfirst_changed_rule"
  for shape in [Shape.alkene,.fused,.spiro,.cumulene,.saturated] do
    let some (octyl,_) := molecule shape 8 | throw (IO.userError "invalid octyl graph")
    let some (decyl,_) := molecule shape 10 | throw (IO.userError "invalid decyl graph")
    let name := match shape with
      | .alkene => "cyclooctene" | .fused => "fused alkene" | .spiro => "spiro alkene"
      | .cumulene => "ring cumulene" | .saturated => "saturated ring"
    for prior in [[],[1],[2,1]] do
      runCase name octyl decyl 0 7 prior true (some "none")
      runCase name decyl octyl 0 7 prior true (some "none")
    runCase (name ++ " outside history") octyl decyl 4 3 [] false (some "1a")
  let some (base,side) := molecule .alkene 8 | throw (IO.userError "invalid isotope control")
  let some (decyl,decylSide) := molecule .alkene 10 | throw (IO.userError "invalid decyl reference")
  unless side == decylSide && (transfer? decyl base side []).isSome && (transfer? decyl base side [1]).isNone do
    throw (IO.userError "unexpected source-bound result for the octyl target")
  let isotope := fun (i : Nat) =>
    {base with atoms := base.atoms.set i {element := .C, isotope? := some 13}}
  runCase "13C inside ring arm" base (isotope 4) 0 7 [] false (some "2")
  runCase "13C on pendant" base (isotope side) 0 7 [] true (some "none")

end FragmentTransfer
def main : IO Unit := FragmentTransfer.replay
