import TetraStereo.Engine.RingHistoryConstitutionalHand
import TetraStereo.Examples.DeepRingHistoryControl
import TetraStereo.Engine.RingSparseFoldedReport

/-! Isotope substitution at zero-based atom 4 on the published VS211 and VS212
geometries. The original validation annotations apply to the unmodified decalin. -/
open TetraStereo TetraStereo.OneCenter TetraStereo.Engine TetraStereo.Examples
open LocalizedGenericMarkedRecalculation (readback?)
open DeepRingHistoryControl (isotopeControl)

def main : IO Unit := do
  let orders := [[1,2,6,10],[0,3,8,11]]
  for (name,g,expected) in [("VS211",DecalinPublishedCoordinates.vs211,[RS.S,.R]),
      ("VS212",DecalinPublishedCoordinates.vs212,[.S,.S])] do
    for reflected in [false,true] do
      let xyz := if reflected then ⟨g.positions.map CartesianPoint3.reflectX⟩ else g
      let some i := LocalizedChemicalRing.admitRawSpatial? isotopeControl xyz |
        throw (IO.userError s!"{name} rejected structure")
      unless LocalizedChemicalRing.coordinatesAdmitted i &&
          (RingHydrogenCompletion.plan isotopeControl).isEmpty do
        throw (IO.userError s!"{name} failed the coordinate or hydrogen premise of the raw theorem")
      for (id,order,h) in (List.range 2).zip (orders.zip expected) do
        let actual := RingHistoryConstitutionalHand.order? isotopeControl [id]
        unless actual == some order do
          throw (IO.userError s!"{name} atom {id} expected order {order}, got {actual}")
        let hand := actual.bind (readback? (RingWrittenPHReadings.geometry xyz))
        unless hand == some (if reflected then h.swap else h) do
          throw (IO.userError s!"{name} atom {id} reflected={reflected} got {repr hand}")
      let rows : RingGroupedReport.Report := expected.zipIdx.map fun (h,id) =>
        let original := if reflected then h.swap else h
        (id,some (.chiral original,.chiral original.swap))
      unless RingSparseFoldedReport.fromRaw? isotopeControl xyz [0,1] == some rows do
        throw (IO.userError s!"{name} reflected={reflected} expected public rows {repr rows}")
    IO.println s!"{name} carbon-13 control: both bridgehead orders and both reflected hands verified"
