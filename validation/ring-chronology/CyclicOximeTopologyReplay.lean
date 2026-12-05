import CyclicOximeTopologyCoupling
import CyclicOximeCouplingReplay

namespace CyclicOximeTopologyReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingAlkeneAuxiliary
open CyclicOximeSparseStem CyclicOximeAuxiliaryRanks
open private raw forked from CyclicOximePair
open private nested rotate from CyclicOximeCouplingReplay

private def check (r t : Nat) (mol : RawMolecule) (tip : Tip) : IO Unit := do
  let base := mol.withExplicitHydrogens
  let cut := r-1
  let m := rotate base cut
  let move := fun a => (a+base.atomCount-cut)%base.atomCount
  let center := r/2
  let some h := (m.writtenNeighbors (move center)).find? (fun u => m.atomZAt u == 1) |
    throw (IO.userError "missing donor hydrogen")
  let some pred := CyclicOximeTopologyCoupling.certify? m (move r) (move 0) |
    throw (IO.userError s!"missing descriptor coupling at {r}/{t}/{repr tip}")
  unless pred.val == ⟨t,center-1,tip⟩ do
    throw (IO.userError "wrong pendant, ring length or tip in descriptor prediction")
  for up in [false,true] do
    let root := move 0
    let n := move r
    let path := (List.range center).map (fun j => move (if up then j+1 else r-(j+1)))
    let p := move (r+2)
    let a := move (if up then center-1 else center+1)
    let b := move (if up then center+1 else center-1)
    let k := center-1
    unless (CyclicOximeTopologyOrder.certify? m root n path tip t k p a b h).isSome do
      throw (IO.userError s!"missing topology proof at r={r}, t={t}, tip={repr tip}, up={up}")
    unless invariantDonorOrder? m root path [(root,n)] == some (ranked tip t k p a b h) do
      throw (IO.userError "public rank disagrees with predicted order")
    unless (CyclicOximeTopologyOrder.certify? m root n path tip t k p b a h).isNone do
      throw (IO.userError "accepted reversed closure and live arm")

#eval show IO Unit from do
  let mut count := 0
  for r in [4,6,8,10,12,14,16] do
    let k := r/2-1
    for t in [k-1,k,k+1] do
      for (mol,tip) in [(raw r (t+1) true,Tip.methyl),(forked r (t+1) 2,.methine),(nested r t 2 3,.quaternary)] do
        check r t mol tip
        count := count+1
  IO.println s!"{count} renumbered oximes, {2*count} directed cuts, {4*count} copy projections. Every topology certificate produced the predicted public donor order and all {count} descriptor-coupling certificates succeeded. All {2*count} swapped-arm controls were rejected."

end CyclicOximeTopologyReplay
