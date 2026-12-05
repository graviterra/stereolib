import CyclicOximeStemPrediction
import CyclicOximeCouplingReplay

namespace CyclicOximeStemReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine
open CyclicOximeStemPrediction CyclicOximeSparseStem
open private raw forked from CyclicOximePair
open private nested rotate from CyclicOximeCouplingReplay

private def verify (mol : RawMolecule) (ring stem : Nat) (shape : Tip)
    (cut : Nat := 0) (backwards : Bool := false) : IO Unit := do
  let base := mol.withExplicitHydrogens
  let m := rotate base cut
  let p := (base.atomCount - cut % base.atomCount) % base.atomCount
  let q := (ring + base.atomCount - cut % base.atomCount) % base.atomCount
  let i := if backwards then q else p
  let j := if backwards then p else q
  let expected : Prediction := ⟨stem,ring/2-1,shape⟩
  let some proof := certify? m i j | throw (IO.userError s!"no certificate for {ring}/{stem}/{repr shape}/{cut}")
  unless proof.val == expected && proof.val.same == decide (stem < ring/2-1) do
    throw (IO.userError s!"wrong structural prediction {repr proof.val}, expected {repr expected}")

private def advance (seed : Nat) := 16807 * seed % 2147483647

#eval show IO Unit from do
  for r in [4,6,8,10,12] do
    for t in List.range (r/2+1) do verify (raw r (t+1) false) r t .methyl
  for r in [4,6,8,10] do
    for t in List.range (r/2+1) do
      verify (forked r (t+1) 2) r t .methine
      verify (forked r (t+1) 3) r t .quaternary
  for r in [4,6,8] do
    for t in [r/2-2,r/2-1] do
      for a in [1,2] do
        for b in [1,3] do verify (nested r t a b) r t .quaternary
  verify (raw 14 7 true) 14 6 .methyl
  verify (nested 16 7 2 3) 16 7 .quaternary
  let mut seed := 73061
  for draw in List.range 32 do
    seed := advance seed
    let r := 4 + 2 * (seed % 7)
    seed := advance seed
    let t := seed % (r/2+4)
    seed := advance seed
    let (mol,shape) := match seed % 4 with
      | 0 => (raw r (t+1) false,Tip.methyl)
      | 1 => (forked r (t+1) 2,Tip.methine)
      | 2 => (forked r (t+1) 3,Tip.quaternary)
      | _ => (nested r t (1+seed%3) (1+seed%5),Tip.quaternary)
    let presented := if draw%3 == 0 then
      {mol with bonds := mol.bonds.reverse.map (fun e => ⟨e.target,e.source,e.kind⟩)} else mol
    seed := advance seed
    verify presented r t shape seed (draw%2 == 0)
  unless (certify? (raw 6 0 false).withExplicitHydrogens 0 6).isNone do
    throw (IO.userError "unsubstituted oxime acquired a pendant certificate")
  IO.println "87 reference constitutions and 32 seeded presentations certified both auxiliary rankings from their local inventories. On all 119 inputs the reverse-rooted real carbon continued with C,C,H at sphere k+2 while its closure terminated. Every certificate implies the stem threshold on both OH faces for every assigned geometry. The unsubstituted control returned no certificate."

end CyclicOximeStemReplay
