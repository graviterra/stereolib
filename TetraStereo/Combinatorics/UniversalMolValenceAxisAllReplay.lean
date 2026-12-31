import TetraStereo.Combinatorics.UniversalMolValenceAxisAll
import TetraStereo.Combinatorics.UniversalMolValenceAxisReplay

/-!
# Replaying the geometry gate on unassigned axes

The old and new checks below include the same straight-segment embedding
test and use identical expanded coordinates. These are synthetic poses,
without an energy, bond-length or valence requirement.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.All.Replay
open OneCenter
open MolQuery (Supply expanded restrictTo)

def run (src : String) (q : ℚ) (x : Supply) : Option Bool := do
  let c ← (parseAndNormalizeOpenSMILESCertified src).toOption
  let m := expanded c
  let f ← All.compile? m q
  return f.check (restrictTo m x) &&
    check (List.finRange m.atomCount) (MolGuard.sparseRows m) (restrictTo m x)

theorem run_iff {src : String} {c : MolQuery.Cert}
    (parse : parseAndNormalizeOpenSMILESCertified src = .ok c) (q : ℚ) (x : Supply) :
    run src q x = some true ↔
      let m := expanded c
      let p := decode (fun i => (restrictTo m x i : ℝ))
      All.Holds m q p ∧ Function.Injective p ∧ MolDecalin.Embedded m p := by
  simp only [run,parse,Except.toOption,Option.pure_def]
  rw [← All.compile_iff]
  cases h : All.compile? (expanded c) q with
  | none => simp [h]
  | some f =>
    simp [h,Universal.Formula.check_iff,check_iff _ _ _ List.mem_finRange,Realizes]
    exact fun _ inj => MolGuard.sparseRows_iff _ _ inj

def profile (src : String) : Option (ℕ × Bool × Bool) := do
  let c ← (parseAndNormalizeOpenSMILESCertified src).toOption
  let m := expanded c
  return (m.atomCount,(Tilt.compile? m 1).isSome,(All.compile? m 1).isSome)

def ethene (y z : ℚ) : Supply := fun i =>
  [![0,0,0],![1,0,0],![-1,1,0],![-1,-1,0],![2,y,z],![2,-y,-z]].getD i ![0,0,0]

/-- The C/C mark is shared with a second double bond whose far end
has no mark. Only that terminal CH₂ group moves. -/
def diene (y z : ℚ) : Supply := fun i =>
  [![-1,1,0],![0,0,0],![1,0,0],![2,-1,0],![3,-1,0],
   ![-1,-1,0],![2,1,0],![1,-2,0],![4,-1+y,z],![4,-1-y,-z]].getD i ![0,0,0]

set_option synthInstance.maxSize 512
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem allene_unsupported : profile "C=C=C" = some (7,true,false) := by decide +kernel
theorem ethene_supported : profile "C=C" = some (6,true,true) := by decide +kernel
theorem diene_supported : profile "F/C=C/C=C" = some (10,true,true) := by decide +kernel

assert_kernel_only run_iff
assert_kernel_only allene_unsupported
assert_kernel_only ethene_supported
assert_kernel_only diene_supported

#guard Axis.Replay.run "C=C" 1 (ethene 0 1) == some true
#guard run "C=C" 1 (ethene 0 1) == some false
#guard run "C=C" 1 (ethene 1 0) == some true
#guard run "C=C" 1 (ethene (-1) 0) == some true
#guard run "C=C" (1/2) (ethene 0 1) == some true
#guard run "C=C" (51/100) (ethene 0 1) == some false

#guard Axis.Replay.run "F/C=C/C=C" 1 (diene 0 1) == some true
#guard run "F/C=C/C=C" 1 (diene 0 1) == some false
#guard run "F/C=C/C=C" 1 (diene 1 0) == some true
#guard run "F/C=C\\C=C" 1 (diene 1 0) == some false

#guard [1,-1].all fun y =>
  run "C1=NCCCCCC1" 1 (Axis.Replay.imine y 1) == some true &&
  run "FN=NF" 1 (Axis.Replay.azo y 0) == some true &&
  run "FN=NF" 1 (Axis.Replay.azo y 1) == some false

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.All.Replay
