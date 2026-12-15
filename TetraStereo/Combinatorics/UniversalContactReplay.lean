import TetraStereo.Combinatorics.UniversalContactClassify
import TetraStereo.Combinatorics.UniversalContactFull
import TetraStereo.Combinatorics.UniversalContactSafeReplay
import TetraStereo.Combinatorics.UniversalContactWitness

/-!
# Exact replays on six and five labelled sites

Changing a single floor from 48/25 to 2 doubles the number of spatial
path components. Both specified poses still pass. On equal tips the
greatest weak solution can collapse two labels. The strict predecessor
can preserve distinctness, unless the contact itself forces collision.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan
open UniversalStereo

namespace RationalRemote

theorem costs (r : ℚ) :
    (D r).solveM.steps = 481 ∧ (D r).classifyM.steps = 566 ∧
      (D r).fullSolveM.steps = 1401 ∧ ((D r).fullPathM p q).steps = 986 := by
  rw [Data.solveM_steps,Data.classifyM_steps,Data.fullSolveM_steps,full_steps]
  rw [show (D r).xs.length = 3 by rfl,show (D r).es.length = 3 by rfl]
  decide +kernel

theorem boundary :
    (D (48/25)).S = 244/125 ∧
    (D (48/25)).classifyM.out = .power 1 ∧
    (D (48/25)).fullSolveM.out = some true := by
  decide +kernel

theorem interior :
    (D 2).S = 1852/975 ∧ (D 2).classifyM.out = .power 2 ∧
      (D 2).fullSolveM.out = some true := by
  decide +kernel

theorem absent : (D 3).classifyM.out = .infeasible ∧
    (D 3).fullSolveM.out = some false := by
  decide +kernel

theorem split :
    Nat.card (ZerothHomotopy (D (48/25)).region) = 2 ∧
    Nat.card (ZerothHomotopy (D 2).region) = 4 := by
  have a := Data.classifyM_correct (listed (48/25))
  have b := Data.classifyM_correct (listed 2)
  rw [boundary.2.1] at a
  rw [interior.2.1] at b
  exact ⟨a.2.2,b.2.2⟩

assert_kernel_only costs
assert_kernel_only boundary
assert_kernel_only interior
assert_kernel_only absent
assert_kernel_only split

end RationalRemote

namespace SafeExchange

def upper (u : ℚ) := { D with hi := fun _ => u }

theorem cases :
    (upper 0).solveM.out = some true ∧ (upper 0).fullSolveM.out = some false ∧
    (upper 1).S = 68/25 ∧ ((upper 1).chooseM (upper 1).S).out = 6204/2575 ∧
    ((upper 1).trialM (upper 1).pairsM.out (upper 1).S (upper 1).S).out = false ∧
    (upper 1).fullSolveM.out = some true := by
  decide +kernel

theorem compiled :
    ¬ (compile (upper 0).indexed.atoms (upper 0).indexed.constraints).Sat ∧
      (compile (upper 1).indexed.atoms (upper 1).indexed.constraints).Sat :=
  ⟨(((upper 0).fullSolveM_false).mp cases.2.1).2.2,
    (((upper 1).fullSolveM_true).mp cases.2.2.2.2.2).2.2⟩

assert_kernel_only cases
assert_kernel_only compiled

end SafeExchange
end TetraStereo.Combinatorics.Universal.Flip.Fan
