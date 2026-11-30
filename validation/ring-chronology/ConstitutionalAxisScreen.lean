import TetraStereo.Engine.RingMonoalkeneReport

open TetraStereo.OneCenter TetraStereo.Engine.RingMonoalkeneReport

private structure Graph where
  n : Nat
  p : Nat
  q : Nat
  a : Nat
  b : Nat
  exchange : Bool
  smiles : String
  z : List Nat
  edges : List (List Nat)
  deriving Lean.FromJson

private def parseAtom : Nat → Except String AtomSpec
  | 6 => pure (AtomSpec.aliphatic .C)
  | 1 => pure (AtomSpec.aliphatic .H)
  | _ => throw "expected carbon or hydrogen atomic number"

private def parseBond (count : Nat) (fields : List Nat) : Except String RawBond := do
  let [a,b,kind] := fields | throw "expected exactly three bond fields"
  unless a < count && b < count && a != b do
    throw "invalid bond endpoints"
  match kind with
  | 1 => return ⟨a,b,.single⟩
  | 2 => return ⟨a,b,.double⟩
  | _ => throw "expected single or double bond"

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected graphs"
  let output ← IO.getStdout
  for line in (← IO.FS.readFile path).splitOn "\n" do
    unless line.isEmpty do
      let c ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson? (α := Graph))
      let atoms ← IO.ofExcept (c.z.mapM parseAtom)
      let bonds ← IO.ofExcept (c.edges.mapM (parseBond c.z.length))
      let m : RawMolecule := { atoms := atoms, bonds := bonds }
      unless supported m && Exocyclic.exocyclicAxis m c.p c.q do throw <| IO.userError c.smiles
      let some l := key? m c.p c.a | throw <| IO.userError c.smiles
      let some r := key? m c.p c.b | throw <| IO.userError c.smiles
      let a := RawMolecule.compareSparseCanonicalLayers RawMolecule.compareCIPAtomicLabel l.rule1a r.rule1a
      let b := RawMolecule.compareSparseCanonicalLayers RawMolecule.compareRule1bRootDistance l.rule1b r.rule1b
      let stage := if a != .eq then "1a" else if b != .eq then "1b" else "tied"
      output.putStrLn s!"{c.n} {stage} {c.exchange} {c.smiles}"
      output.flush
