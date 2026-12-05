import CyclicOximeReflectionCoupling
import CyclicOximeCouplingReplay

namespace CyclicOximeReflectionReplay
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine CyclicOximeSparseStem
open private raw forked from CyclicOximePair
open private nested rotate from CyclicOximeCouplingReplay

#eval show IO Unit from do
  let mut count := 0
  for r in [4,6,8,10,12,14,16] do
    let k := r/2-1
    for t in [k-1,k,k+1] do
      for (mol,tip) in [(raw r (t+1) true,Tip.methyl),(forked r (t+1) 2,.methine),(nested r t 2 3,.quaternary)] do
        let base := mol.withExplicitHydrogens
        let cut := r-1
        let m := rotate base cut
        let move := fun a => (a+base.atomCount-cut)%base.atomCount
        let some w := CyclicOximeReflectionCoupling.certify? m (move r) (move 0) |
          throw (IO.userError s!"no structural coupling proof at {r}/{t}/{repr tip}")
        unless w.val == ⟨t,k,tip⟩ && w.val.same == decide (t < k) do
          throw (IO.userError s!"wrong descriptor pairing at {r}/{t}")
        count := count+1
  IO.println s!"{count} renumbered oxime presentations derived the seqCis/R threshold from both auxiliary certificates, the raw return circuit and the physical arm exchange. Each certificate covers every assigned geometry."
end CyclicOximeReflectionReplay
