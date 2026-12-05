import TetraStereo.Engine.RingAlkenePriorityTransfer
import TetraStereo.Engine.RingAlkeneConfiguration

/-! Compare the decyl reference ligand and its ring arm with the complete
production Rule 1a tables of twelve straight chains and a branched control. -/
namespace RingPriorityTransfer
open TetraStereo.Engine TetraStereo.OneCenter RawMolecule RingRationalLigand

private def molecule (length : Nat) (branched : Bool) : RawMolecule :=
  let ring := (List.range 8).map fun i =>
    (⟨i,(i+1)%8,if i == 0 then .double else .single⟩ : RawBond)
  let chain := (List.range length).map fun i =>
    (⟨if i == 0 then 0 else 7+i,8+i,.single⟩ : RawBond)
  -- An optional methyl on pendant carbon 7 gives the 7-methyloctyl control.
  let extra : List RawBond := if branched then [⟨14,8+length,.single⟩] else []
  let m : RawMolecule := { atoms := List.replicate (8+length+extra.length) (.aliphatic .C)
                           bonds := ring ++ chain ++ extra }
  m.withExplicitHydrogens

private inductive Root | fresh | entered | omitPi deriving Repr, DecidableEq

private def key? (m : RawMolecule) (r : Root) (ligand : Nat) : Option Table := do
  let comparison := if r == .omitPi then RingAlkeneConfiguration.withoutAxisPi m 0 1 else m
  let history := if r == .entered then [1,0] else [0]
  return mapCanonicalAtomicLayers (← RingEndocyclicClosure.armKey? comparison history ligand).rule1a

def replay : IO Unit := do
  IO.println "chain\tbranch_at_7\troot\tdecyl_vs_test\tfirst_unequal_sphere\tring_tables_equal\tcis_label"
  for root in [Root.fresh,.entered,.omitPi] do
    let decyl := molecule 10 false
    let some anchor := key? decyl root 8 | throw (IO.userError "no decyl reference")
    let some originalRing := key? decyl root 7 | throw (IO.userError "no decyl ring")
    let tests : List (Nat × Bool) := ((List.range' 1 12).map fun n => (n,false)) ++ [(8,true)]
    for (length,branched) in tests do
      let m := molecule length branched
      let some test := key? m root 8 | throw (IO.userError "missing test ligand")
      let some ring := key? m root 7 | throw (IO.userError "missing ring")
      let pendantOrder := compareTable anchor test
      let d := (List.range' 1 (max anchor.length test.length)).find? fun n =>
        compareTable (anchor.take n) (test.take n) != .eq
      let expectedD := if branched then some 8 else if length == 10 then none else some (min 10 length+1)
      let ringOrder := compareTable ring test
      let ringWins := !branched && match root with
        | .fresh => true | .entered => length ≤ 6 | .omitPi => length ≤ 7
      let expectedRing : Ordering := if ringWins then .gt else .lt
      unless ring == originalRing && pendantOrder == (if branched then .lt else compare 10 length) &&
          d == expectedD && ringOrder == expectedRing do
        throw (IO.userError s!"molecular key mismatch for {length}, branched {branched}, {repr root}")
      -- At the second alkene end the ring carbon outranks its hydrogen.
      let [h] := ((m.writtenNeighbors 1).erase 0).erase 2 | throw (IO.userError "missing H")
      unless (m.atoms[h]?).map (·.element) == some .H do throw (IO.userError "invalid H")
      let construction := if root == .omitPi then RingAlkeneConfiguration.withoutAxisPi m 0 1 else m
      let hist := if root == .entered then [0,1] else [1]
      let some a := RingEndocyclicClosure.armKey? construction hist 2 | throw (IO.userError "missing ring C")
      let some b := RingEndocyclicClosure.armKey? construction hist h | throw (IO.userError "missing H key")
      unless RingEndocyclicClosure.rule1a a b == .gt do throw (IO.userError "H-bearing end mismatch")
      IO.println (String.intercalate "\t" [toString length,toString branched,
        match root with | .fresh => "fresh" | .entered => "entered" | .omitPi => "omitPi",
        (match pendantOrder with | .lt => "<" | .eq => "=" | .gt => ">"),
        (d.map toString).getD "-",toString (ring == originalRing),
        if ringWins then "Z" else "E"])
end RingPriorityTransfer

def main : IO Unit := RingPriorityTransfer.replay
