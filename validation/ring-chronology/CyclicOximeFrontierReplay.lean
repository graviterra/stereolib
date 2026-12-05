import CyclicOximeTerminalInventory
import CyclicOximeCouplingReplay

namespace CyclicOximeFrontierReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary
open CyclicOximeOccurrenceStem CyclicOximeSparseStem CyclicOximeTerminalInventory
open private coreTree? source incidentAt? from TetraStereo.Engine.RingAlkeneAuxiliary
open private raw forked from CyclicOximePair
open private nested from CyclicOximeCouplingReplay

private def certified? (m : RawMolecule) (view : Tree) (sides : List Tree)
    (physical n : Nat) (zs : List Nat) : Option (Σ key, Ray m n zs key) := do
  let [tree] := sides.filter (fun side => (source side).atom == physical) | none
  let tip ← peel? m n tree
  if inv : Inventory m tip.val zs then
    let k ← (key? m (2*m.atomCount+3) 1 view tree).attach
    return ⟨k.val,⟨tree,tip.val,tip.property,inv,⟨_,_,_,k.property⟩⟩⟩
  else none

private def checkView (m : RawMolecule) (tree : Tree) (r t : Nat) (shape : Tip)
    (upper suppress : Bool) : Option Bool := do
  let center := r/2
  let k := center-1
  let path := (List.range center).map fun i => if upper then i+1 else r-(i+1)
  let core := [(0,r)]
  let view := RingCoreCopies.project (RingCoreCopies.joins core)
    (RingCoreCopies.joins (if suppress then core else [])) tree
  let sides ← incidentAt? path none view
  let rays ← donorRays? m 0 path view
  let back := if upper then center-1 else center+1
  let forward := if upper then center+1 else center-1
  let p ← certified? m view sides (r+2) t shape.labels
  let c ← certified? m view sides forward k []
  let n ← certified? m view sides back k (if suppress then [7,6] else [7,7,6])
  let findLayers := fun id => (rays.find? (fun a => a.atom == id)).map (fun a => a.key.rule1a)
  let pl ← findLayers (r+2)
  let cl ← findLayers forward
  let nl ← findLayers back
  return (source c.2.tip).atom == 0 && (source c.2.tip).provenance == .ringDuplicate 0 &&
    (source n.2.tip).atom == 0 && (source n.2.tip).provenance == .realAtom &&
    pl == p.1.constitutional.rule1a && cl == c.1.constitutional.rule1a && nl == n.1.constitutional.rule1a &&
    firstAt 1 pl cl == some (min t k + 2,if t < k then shape.early else .gt) &&
    firstAt 1 pl nl == some (min t k + 2,if t < k then shape.early else .lt)

private def verify (mol : RawMolecule) (r t : Nat) (shape : Tip) : IO Unit := do
  let m := mol.withExplicitHydrogens
  let some tree := coreTree? m 0 [(0,r)] | throw (IO.userError "missing core")
  for up in [false,true] do
    for suppress in [false,true] do
      unless checkView m tree r t shape up suppress == some true do
        throw (IO.userError s!"uncertified frontier r={r} t={t} tip={repr shape} up={up} suppress={suppress}")
  let same := decide (t < r/2-1)
  unless ringCyclicOximeCoupling? m 0 r == some ⟨same,same⟩ do
    throw (IO.userError s!"coupling r={r} t={t}")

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
  IO.println "87 ring constitutions, 348 certified three-ray views, 696 exact deciding-sphere comparisons and 87 public coupling predictions passed. The 16-membered threshold case first differs at sphere IX."

end CyclicOximeFrontierReplay
