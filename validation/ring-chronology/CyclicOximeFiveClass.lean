import CyclicOximeClassCensus

namespace CyclicOximeFiveClass
open TetraStereo.OneCenter TetraStereo.Engine RingOximeClosureClasses
open CyclicOximePendantConformers (molecule)
open private points labels from CyclicOximePendantConformers

#eval show IO Unit from do
  let some s := (← CyclicOximeClassCensus.samples).find? (·.name == "fused-and-bridge")
    | throw (IO.userError "missing graph")
  let m ← molecule s
  let ps ← points s
  let report := configuration? m ⟨ps⟩ 0 4
  unless report.map (·.center) == some 2 && labels report == s.original do
    throw (IO.userError s!"five-class report {labels report}")
  IO.println s!"fused-and-bridge: all 32 policies give a common reading, original report {labels report}."
end CyclicOximeFiveClass
