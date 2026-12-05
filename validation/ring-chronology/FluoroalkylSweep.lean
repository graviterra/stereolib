import FluoroalkylCut

/-! Differential replay of one fixed pair of mirror frames, across every
internal methylene cut of each ring in the stated size grid. -/
namespace FluoroalkylSweep
open TetraStereo.OneCenter TetraStereo.Engine FluoroalkylCut

private def labels (ring side cut : Nat) : IO (String × String) := do
  let graph := skeleton ring side
  let mol := if cut = 0 then graph.withExplicitHydrogens
    else RingOpeningDonor.cutAndCap graph cut (cut+1)
  let donorH := ring + side + (if cut = 0 then 1 else 3)
  match rank? mol with
  | none => return ("unassigned","unassigned")
  | some ranked =>
    if ranked = [ring-1,1,ring,donorH] then return ("R","S")
    if ranked = [ring-1,ring,1,donorH] then return ("S","R")
    throw (IO.userError s!"Unexpected order {ranked} for ring {ring}, side {side}, cut {cut}")

#eval show IO Unit from do
  for ring in [5:13] do
    for side in [1:9] do
      for cut in [0:ring-2] do
        let (right,left) ← labels ring side cut
        IO.println s!"{ring}\t{side}\t{cut}\t{right}\t{left}"

end FluoroalkylSweep
