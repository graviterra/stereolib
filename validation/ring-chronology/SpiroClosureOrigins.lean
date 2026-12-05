import TetraStereo.Engine.RingRawForkExchange

/-! In spiropentane, the same closing bond represents different occurrences of
the spiro carbon along two paths. Measure from the direct occurrence in both
cases, so a lookup by physical atom alone would misread the longer path. -/
namespace SpiroClosureOrigins
open TetraStereo.OneCenter TetraStereo.Engine
open private RingAlkeneAuxiliary.coreTree? RingAlkeneAuxiliary.source RingAlkeneAuxiliary.children
  from TetraStereo.Engine.RingAlkeneAuxiliary

private def molecule : RawMolecule :=
  { atoms := (List.replicate 5 Element.C ++ List.replicate 8 Element.H).map AtomSpec.aliphatic
    bonds := ([(0,1),(1,2),(2,0),(2,3),(3,4),(4,2),
      (0,5),(0,6),(1,7),(1,8),(3,9),(3,10),(4,11),(4,12)] : List (Nat × Nat)).map
      fun (a,b) => ⟨a,b,.single⟩ }

private def readClosure? (path : List Nat) : Option (List Nat × Nat × Nat) := do
  let view ← RingAlkeneAuxiliary.coreTree? molecule 0 []
  let focus ← RingTwoSidedDonors.follow? [2] ⟨view,none⟩
  let parent ← RingTwoSidedDonors.follow? path ⟨view,none⟩
  let [n] := ((RingAlkeneAuxiliary.children parent.tree).map RingAlkeneAuxiliary.source).filter
    (fun n => n.atom == 2) | none
  let .ringDuplicate d := n.provenance | none
  let origin ← RingAuxiliaryClosureChoice.origin? view n d
  let distance := fun metric => RingAuxiliaryClosureChoice.distance? metric view
    (RingAlkeneAuxiliary.source focus.tree).history n.depth n
  return (origin.history.reverse, ← distance .construction, ← distance .auxiliary)

theorem two_routes_one_closing_bond :
    readClosure? [1,2,3,4] = some ([0,1,2],2,3) ∧
    readClosure? [2,3,4] = some ([0,2],1,0) := by decide

private def keyCount? (path : List Nat) (metric : RingAuxiliaryClosureChoice.Metric) := do
  let view ← RingAlkeneAuxiliary.coreTree? molecule 0 []
  let c ← RingTwoSidedDonors.follow? path ⟨view,none⟩
  return (← RingAuxiliaryClosureChoice.keysAt? molecule 0 path metric view c).length

/-- At the spiro carbon both the direct and indirect arrivals supply four keys.
The neighboring hydrogen fails the site admission guard. -/
theorem spiro_key_tables (metric : RingAuxiliaryClosureChoice.Metric) :
    keyCount? [2] metric = some 4 ∧ keyCount? [1,2] metric = some 4 ∧
    keyCount? [5] metric = none := by
  cases metric <;> decide

end SpiroClosureOrigins
assert_kernel_only SpiroClosureOrigins.two_routes_one_closing_bond
assert_kernel_only SpiroClosureOrigins.spiro_key_tables
