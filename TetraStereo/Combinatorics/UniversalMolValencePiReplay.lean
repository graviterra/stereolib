import TetraStereo.Combinatorics.UniversalMolValencePiCircuit

/-! # Replay the old count, its cycle verdict, and the new count on the same graph -/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Lewis.Pi
open OneCenter HexagonStrip
open MolQuery (expanded)

/-- `none` on the outside means input failure or bad indices. `none` in
the third field means no admissible count for this ring under this profile. -/
def compareRing (src : String) (ids : List ℕ) (r : Profile := #[]) :
    Option (ℕ × Bool × Option ℕ) :=
  match parseAndNormalizeOpenSMILESCertified src with
  | .error _ => none
  | .ok c =>
    let m := expanded c
    if h : ∀ i ∈ ids, i < m.atomCount then
      let xs := ids.attach.map fun i => (⟨i.val,h i.val i.property⟩ : Site m)
      let old : AromaticCycle := ⟨ids⟩
      some (old.piElectrons m, old.valid m, count? r m xs)
    else none

set_option maxHeartbeats 6500000 in
theorem pyridine : compareRing "n1ccccc1" [0,1,2,3,4,5] = some (7,false,some 6) := by
  decide +kernel

set_option maxHeartbeats 6500000 in
theorem pyrrole : compareRing "[nH]1cccc1" [0,1,2,3,4] = some (6,true,some 6) := by
  decide +kernel

#guard compareRing "n1cnccc1" [0,1,2,3,4,5] == some (8,false,some 6)
#guard compareRing "c1n[nH]cc1" [0,1,2,3,4] == some (7,false,some 6)
#guard compareRing "o1cccc1" [0,1,2,3,4] == some (6,true,some 6)
#guard compareRing "s1cccc1" [0,1,2,3,4] == some (6,true,some 6)
#guard compareRing "Cn1cccc1" [1,2,3,4,5] == some (6,true,some 6)
#guard compareRing "n1ncnnc1" [0,1,2,3,4,5] == some (10,true,some 6)
#guard compareRing "c1cccc1" [0,1,2,3,4] == some (5,false,none)
#guard compareRing "c1ccc2ccccc2c1" [0,1,2,3,8,9] == some (6,true,none)
#guard compareRing "n1ccccc1" [0,1,2,3,4,5] #[some {slots := 4,vacant := 1}]
  == some (7,false,none)
#guard compareRing "c1ccccc1" [0,1,2,3,4,0] == some (6,true,none)
#guard compareRing "c1ccccc1" [0,1,2,4,3,5] == some (6,true,none)

/- A synthetic circuit that passes the optional test in the other direction. -/
set_option maxHeartbeats 6500000 in
theorem false_positive : compareRing "n1cnc1" [0,1,2,3] = some (6,true,some 4) := by
  decide +kernel

assert_kernel_only false_positive
assert_kernel_only pyridine
assert_kernel_only pyrrole
end TetraStereo.Combinatorics.UniversalStereo.Valence.Lewis.Pi
