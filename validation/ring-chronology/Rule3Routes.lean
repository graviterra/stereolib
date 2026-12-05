import TetraStereo.Engine.RingRule3Routes

/-! Route-dependent Rule 3 on the fully hydrogenated 1,3-diethylidenecyclobutane
graph from random-rings/alkene-auxiliaries/cases.jsonl (family "bluebook"). -/
namespace Rule3RoutesWitness
open TetraStereo.OneCenter TetraStereo.Engine RingAlkeneAuxiliary
open private Frame.expand lookup from TetraStereo.Engine.RingAlkeneAuxiliary

private def diene : RawMolecule where
  atoms := List.replicate 8 (.aliphatic .C) ++ List.replicate 12 (.aliphatic .H)
  bonds := ([(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(2,6),(6,7),
    (1,8),(1,9),(3,10),(3,11),(4,12),(5,13),(5,14),(5,15),(6,16),
    (7,17),(7,18),(7,19)] : List (Nat × Nat)).map fun (p,q) =>
      ⟨p,q,if (p,q) == (0,4) || (p,q) == (2,6) then .double else .single⟩

private def remote : RingAlkeneAuxiliary.Frame := ⟨2,6,1,3,7,16⟩
private def readRemote (x : Option Bool) := lookup (Frame.expand remote x)
private def rank (x : Option Bool) (past : List Nat) :=
  RingRule3Routes.rank? diene (readRemote x) 0 4 past

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def expected (x : Option Bool) : Option Rank :=
  x.map fun cis => if cis then ⟨1,3,some 3⟩ else ⟨3,1,some 3⟩

private def histories : List (List Nat) :=
  [[], [4], [12,4], [5,4], [13,5,4], [14,5,4], [15,5,4]]

/-- Exhaustive enumeration of simple, bonded histories with both candidate
ligands exterior to the path. All twenty atoms are permitted. -/
theorem diene_histories (past : List Nat) :
    RingRoutePriorityBounds.IsRoute diene (List.range 20) 0 1 3 past ↔ past ∈ histories := by
  constructor
  · intro legal
    let test := fun xs => xs ∈ histories
    have done : RingRoutePriorityBounds.findFailingRoute diene (List.range 20) 0 1 3
        (fun _ => false) test [] = none := by decide +kernel
    have spec := RingRoutePriorityBounds.findFailingRoute_spec (m := diene) (allowed := List.range 20)
      (p := 0) (a := 1) (c := 3) (fun _ => false) test (by simp) []
      (by simp [RingRoutePriorityBounds.IsRoute])
    rw [done] at spec
    exact spec past legal List.nil_suffix
  · intro h
    simp only [histories,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold RingRoutePriorityBounds.IsRoute <;> decide +kernel

#eval show IO Unit from do
  for past in histories do
    for x in [none,some true,some false] do
      unless rank x past == expected x do
        throw (IO.userError s!"Unexpected rank on history {past} for remote reading {x}")
    IO.println s!"{past}: remote cis -> arm 1, trans -> arm 3 (sphere III), missing -> unresolved"
  unless RingRule3Routes.check? diene (readRemote none) [4] [4] 0 4 1 ==
      some (.witness [4] none) &&
      RingRule3Routes.check? diene (readRemote (some false)) [4] [4] 0 4 1 ==
      some (.witness [4] (some ⟨3,1,some 3⟩)) &&
      RingRule3Routes.check? diene (readRemote (some true)) (List.range 20) [] 0 4 1 ==
      some .uniform do throw (IO.userError "incorrect search witness")

end Rule3RoutesWitness

assert_kernel_only TetraStereo.Engine.RingRule3Routes.rank_independent
assert_kernel_only TetraStereo.Engine.RingRule3Routes.failure_spec
assert_kernel_only Rule3RoutesWitness.diene_histories
