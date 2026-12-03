import TetraStereo.Examples.CumuleneRingEndTheorem

/-! Replay the mask-independent arm check and both actual donor frames.
Small orders exhaust the mask lattice. Higher orders remove each bond in turn
from the fully suppressed mask to test the predicted switch at every position. -/
open TetraStereo.Examples.CumuleneRingFamily TetraStereo.Engine TetraStereo.OneCenter

def main : IO Unit := do
  for k in [0,1,2,3,4,7,8] do
    unless (ringArmAgreement? k).isSome do throw (IO.userError s!"order {k} failed the shared-arm check")
    let m := molecule k
    let g := geometry k m
    let es := interior k
    let masks := if k ≤ 4 then es.sublists else [[], es] ++ es.map (es.erase ·)
    for s in masks do
      let full := s == es
      let some actualBits := ringWins? k s | throw (IO.userError s!"order {k} missing ring winner")
      unless actualBits == (full,!full) do throw (IO.userError s!"order {k} wrong winners on {s}")
      let some (_,_,RingAlkeneDonors.End.hands x y) := ringEnd? k s | throw (IO.userError "missing shared donor plan")
      let donor := m.writtenNeighbors (sharedDonor k)
      unless decide (x.Perm donor) && decide (y.Perm donor) do throw (IO.userError "wrong donor neighbour set")
      unless RawMolecule.permutationIsEven x == full && RawMolecule.permutationIsEven y == !full do
        throw (IO.userError s!"order {k} wrong frame parity on {s}")
      unless RingAlkeneAuxiliary.cumuleneInteriorChoice? m g 0 (far k) s == some (expected k full) do
        throw (IO.userError s!"order {k} descriptor mismatch")
    IO.println s!"order {k}, {m.atomCount} atoms, {masks.length} masks: donor frames, both parities, ring winners and public descriptors agree"
  -- Exercise the shared premise without enumerating the larger mask lattices.
  for k in [5,6,9,10,12,16,20,24,32] do
    unless (ringArmAgreement? k).isSome do throw (IO.userError s!"order {k} failed the shared-arm check")
    IO.println s!"order {k}, {(molecule k).atomCount} atoms: mask-independent arm agreement"
