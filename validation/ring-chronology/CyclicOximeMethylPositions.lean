import CyclicOximeOrdinaryProof

namespace CyclicOximeMethylPositions
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine
open private sample pose? from CyclicOximeOffCenter

/- Exhaust every non-entry methyl position in each side ring, including the
two numberings of an off-center position and the even-ring antipodal control. -/
#eval show IO Unit from do
  let mut ordinary := 0
  let mut enantiomorphic := 0
  for size in List.range' 3 8 do
    for offset in List.range' 1 (size-1) do
      let m := sample 4 0 size offset
      let read (reflect : Bool) := do
        let g ← pose? m 4 0 size offset true true true true reflect
        ringCyclicOximeConfiguration? m g 0 4
      let some a := read false | throw (IO.userError s!"missing configuration at {size}/{offset}")
      let some b := read true | throw (IO.userError s!"missing reflection at {size}/{offset}")
      unless a.atom == .R && b.atom == .S do throw (IO.userError "incorrect main atom")
      match a.bond,b.bond with
      | .alkene ez,.alkene reflected =>
        unless 2*offset != size && ez != .unspecified && ez == reflected do
          throw (IO.userError s!"ordinary descriptor failure at {size}/{offset}")
        ordinary := ordinary+1
      | .enantiomorphicDoubleBond d,.enantiomorphicDoubleBond e =>
        unless 2*offset == size && d != e do throw (IO.userError s!"enantiomorphic descriptor failure at {size}/{offset}")
        enantiomorphic := enantiomorphic+1
      | _,_ => throw (IO.userError s!"mixed descriptor classes at {size}/{offset}")
      if size == 6 && offset == 2 then IO.println s!"Six-membered pendant, methyl two bonds from attachment: {repr a}; mirror: {repr b}"
  IO.println s!"All methyl positions for pendant ring sizes 3 through 10: {ordinary} ordinary E/Z and {enantiomorphic} enantiomorphic placements; both mirrors checked in every case."

end CyclicOximeMethylPositions
