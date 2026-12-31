import TetraStereo.Combinatorics.UniversalMolValenceAxisTilt
import TetraStereo.Combinatorics.UniversalMolGuardSparse

/-!
# Source replays of cyclic imines and an azo axis

Check directional constraints and straight-segment embedding on the same
expanded graph. All coordinates are synthetic. No bond length, bend,
energy, or atom-parity assumption is inferred by this test.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Replay
open OneCenter
open MolQuery (Supply expanded restrictTo)

def profile (src : String) : Option (ℕ × Bool × Option ℕ) := do
  let c ← (parseAndNormalizeOpenSMILESCertified src).toOption
  let m := expanded c
  return (m.atomCount,(MolDirection.compile? m).isSome,(Axis.compile? m).map List.length)

def run (src : String) (q : ℚ) (x : Supply) : Option Bool := do
  let c ← (parseAndNormalizeOpenSMILESCertified src).toOption
  let m := expanded c
  let f ← Tilt.compile? m q
  return f.check (restrictTo m x) &&
    check (List.finRange m.atomCount) (MolGuard.sparseRows m) (restrictTo m x)

theorem run_iff {src : String} {c : MolQuery.Cert}
    (parse : parseAndNormalizeOpenSMILESCertified src = .ok c) (q : ℚ) (x : Supply) :
    run src q x = some true ↔
      let m := expanded c
      let p := decode (fun i => (restrictTo m x i : ℝ))
      Tilt.Holds m q p ∧ Function.Injective p ∧ MolDecalin.Embedded m p := by
  simp only [run,parse,Except.toOption,Option.pure_def]
  rw [← Tilt.compile_iff]
  cases h : Tilt.compile? (expanded c) q with
  | none => simp [h]
  | some f =>
    simp [h,Universal.Formula.check_iff,check_iff _ _ _ List.mem_finRange,Realizes]
    exact fun _ inj => MolGuard.sparseRows_iff _ _ inj

def azo (s z : ℚ) : Supply := fun i =>
  [![-1,1,0],![0,0,0],![2,0,0],![3,s,z]].getD i ![0,0,0]

/-- An eight-site C=N ring with explicit positions for all thirteen
materialized hydrogens. The second argument takes either sign to put
the far part of the ring above or below the plane. -/
def imine (s z : ℚ) : Supply := fun i =>
  let ring : List (Fin 3 → ℚ) :=
    [![0,0,0],![2,0,0],![3,s,0],![4,0,z],![3,2,z],![1,3,z],![-1,2,z],![-1,1,0]]
  if i < 8 then ring.getD i ![0,0,0]
  else if i == 8 then ![-1,-1,0]
  else
    let a := ring.getD (2+(i-9)/2) ![0,0,0]
    ![a 0,a 1,a 2 + (if i%2 == 1 then 1/3 else -1/3)]

set_option synthInstance.maxSize 512
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem azo_count :
    profile "F/N=N/F" = some (4,false,some 1) := by decide +kernel

theorem cyclic_count :
    profile "C1=N/CCCCCC/1" = some (21,false,some 2) := by decide +kernel

assert_kernel_only run_iff
assert_kernel_only azo_count
assert_kernel_only cyclic_count

#guard profile "F/C=N/F" == some (5,false,some 2)
#guard profile "F/C=C/F" == some (6,true,some 3)
#guard profile "F/N=N" == some (4,false,none)
#guard profile "F/N=N/N=N/F" == some (6,false,some 2)

#guard [1,-1].all fun z =>
  run "C1=N/CCCCCC/1" 1 (imine (-1) z) == some true &&
  run "C1=N/CCCCCC/1" 1 (imine 1 z) == some false &&
  run "C1=N/CCCCCC\\1" 1 (imine 1 z) == some true &&
  run "C1=N/CCCCCC\\1" 1 (imine (-1) z) == some false &&
  run "C/1=N/CCCCCC1" 1 (imine 1 z) == some true

-- The adjusted normal cosine is 3/5. The squared margin is 4/5.
#guard [4,-4].all fun z =>
  run "F/N=N/F" (4/5) (azo (-3) z) == some true &&
  run "F/N=N/F" (81/100) (azo (-3) z) == some false &&
  run "F/N=N\\F" (1/5) (azo (-3) z) == some true &&
  run "F/N=N\\F" (21/100) (azo (-3) z) == some false

-- Orthogonal adjusted normals put both senses at exactly 1/2.
#guard ["F/N=N/F","F/N=N\\F"].all fun s =>
  run s (1/2) (azo 0 1) == some true && run s (51/100) (azo 0 1) == some false &&
  run s 0 (azo 0 0) == some false

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Replay
