import TetraStereo.Engine.RingAlkeneConfiguration
import TetraStereo.Engine.RingAlkeneReturnCaps

/-! Acyclic molecular controls for opposite-end returns at a ring double bond. -/
namespace AcyclicReturn
open TetraStereo.OneCenter TetraStereo.Engine RingEndocyclicClosure

private structure Fixture where
  name : String
  atoms : List String
  bonds : List (List Nat)
  points : List (List Int)
  deriving Lean.FromJson

private inductive Cap where
  | hydrogen | methyl | methylene
  deriving DecidableEq, Repr

private def Cap.name : Cap → String
  | .hydrogen => "hydrogen"
  | .methyl => "methyl"
  | .methylene => "methylene"

private def Cap.attach (cap : Cap) (m : RawMolecule) (endAtom : Nat) : RawMolecule :=
  match cap with
  | .hydrogen => m
  | .methyl | .methylene =>
    { atoms := m.atoms ++ [.aliphatic .C], bonds := m.bonds ++
        [⟨endAtom,m.atomCount,if cap == .methyl then .single else .double⟩] }

/-- Open the sole axis in both copies, join p₀=q₁, then complete q₀ and p₁.
All hydrogens already in the input retain their identities. -/
private def opened (m : RawMolecule) (p q : Nat) (l r : Cap) : RawMolecule := Id.run do
  let base := m.bonds.filter fun b => b.kind != .double
  let n := m.atomCount
  let second := base.map fun b => (⟨b.source+n,b.target+n,b.kind⟩ : RawBond)
  let joined : RawMolecule := { atoms := m.atoms ++ m.atoms, bonds := base ++ second ++ [⟨p,q+n,.double⟩] }
  return ((r.attach (l.attach joined q) (p+n)).withExplicitHydrogens)

private def ordering? (m : RawMolecule) (p a b : Nat) : Option Ordering := do
  return rule1a (← armKey? m [p] a) (← armKey? m [p] b)

private def runCase (f : Fixture) : IO Unit := do
  let m : RawMolecule := {
    atoms := f.atoms.map fun z => .aliphatic (if z == "C" then .C else .H)
    bonds := f.bonds.map fun b => ⟨b[0]!,b[1]!,if b[2]! == 2 then .double else .single⟩ }
  let [axis] := m.bonds.filter (fun b => b.kind == .double) | throw (IO.userError "expected monoalkene")
  let p := axis.source
  let q := axis.target
  let q' := q+m.atomCount
  let some fr := RingAlkeneConfiguration.frame? m p q | throw (IO.userError "missing ring frame")
  let frame := fr.val
  let pts := f.points.map fun a => CartesianPoint3.mk (a[0]! : Int) (a[1]! : Int) (a[2]! : Int)
  let some cis := frame.cis? (fun i => pts[i]?) p q | throw (IO.userError "bad original geometry")
  for l in [Cap.hydrogen,.methyl,.methylene] do
    for r in [Cap.hydrogen,.methyl,.methylene] do
      let g := opened m p q l r
      unless RingAlkeneConfiguration.supported g && g.bonds.length+1 == g.atomCount do
        throw (IO.userError "unexpected valence or edge count")
      let some a := ordering? g p frame.leftRing frame.leftOther | throw (IO.userError "missing left key")
      let some b := ordering? g q' (frame.rightRing+m.atomCount) (frame.rightOther+m.atomCount)
        | throw (IO.userError "missing right key")
      let label := if a == .eq || b == .eq then "-" else if cis == ((a == .gt) == (b == .gt)) then "Z" else "E"
      IO.println s!"{f.name}\t{l.name}\t{r.name}\t{repr a}\t{repr b}\t{label}"

def replay : IO Unit := do
  for line in (include_str "random-rings/endocyclic-closure/cases.jsonl").splitOn "\n" do
    if line.isEmpty then continue
    let f ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Fixture))
    if ["exocyclic-003","decyl-0","exocyclic-040","didecyl-cis","didecyl-trans"].contains f.name then runCase f

end AcyclicReturn

def main : IO Unit := AcyclicReturn.replay
