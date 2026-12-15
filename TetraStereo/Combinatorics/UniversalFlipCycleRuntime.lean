import TetraStereo.Combinatorics.UniversalFlipCycleAll
import TetraStereo.Combinatorics.UniversalFlipCycleMeter

/-!
# A checked decision procedure on all positive cyclic edge bands

Invalid bands return none. For valid bands the two endpoint tests
are a complete path test, even when some nonadjacent sites coincide.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

variable {n : ℕ} (xs : List (Fin (n+3))) (l h : Fin (n+3) → ℚ) (p q : Fin (n+3) → QVec)
open HexagonCage.Runtime

theorem cycleM_none (full : ∀ i, i ∈ xs) :
    (cycleM xs l h p q).out = none ↔ ¬ Valid l h := by
  simp [cycleM,Meter.both,boundsM_iff xs l h full]

theorem cycleM_correct (full : ∀ i, i ∈ xs) (good : Valid l h) :
    (cycleM xs l h p q).out = some true ↔
      JoinedIn (polygon (fun i => l i) (fun i => h i)) (embed p) (embed q) := by
  have hl (i) : (0:ℝ) < l i := by exact_mod_cast (good i).1
  rw [positive_cycle hl,← pairM_iff xs l h p q full]
  simp [cycleM,Meter.both,(boundsM_iff xs l h full).mpr good]

theorem cycleM_false (full : ∀ i, i ∈ xs) (good : Valid l h) :
    (cycleM xs l h p q).out = some false ↔
      ¬ JoinedIn (polygon (fun i => l i) (fun i => h i)) (embed p) (embed q) := by
  rw [← cycleM_correct xs l h p q full good]
  simp [cycleM,Meter.both,(boundsM_iff xs l h full).mpr good]

theorem cycleM_work :
    (cycleM (List.finRange (n+3)) l h p q).steps = 32 * (n+3) + 3 := by
  rw [cycleM_steps,List.length_finRange]

assert_kernel_only cycleM_none
assert_kernel_only cycleM_correct
assert_kernel_only cycleM_false
assert_kernel_only cycleM_work
end TetraStereo.Combinatorics.Universal.Flip.Cone
