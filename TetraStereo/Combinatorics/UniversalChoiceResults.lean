import TetraStereo.Combinatorics.UniversalChoiceDualSearchMeter
import TetraStereo.Combinatorics.UniversalChoiceStressEliminate
import TetraStereo.Combinatorics.UniversalChoiceStressIntervals
import TetraStereo.Combinatorics.UniversalChoiceRelabelOrbit
import TetraStereo.Combinatorics.UniversalChoiceReflectionRule
import TetraStereo.Combinatorics.UniversalChoiceRange
import TetraStereo.Combinatorics.UniversalChoiceStressReplay
import TetraStereo.Combinatorics.UniversalChoiceProbeDual
import TetraStereo.Combinatorics.UniversalChoiceMeterEnclose
import TetraStereo.Combinatorics.UniversalChoiceAdamControl
import TetraStereo.Combinatorics.UniversalChoiceCostSurvey

/-! # Exact algebraic outputs, shape counts and contact stability

All statements concern named finite real constraints. The work model
counts arithmetic RAM operations, with unbounded exact words and
constant-time label access. The Python solver is independent.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open HexagonCage UniversalStereo

variable {I : Type} [DecidableEq I] (atoms : List I)
  (cs : List (Constraint I)) (full : ∀ i, i ∈ atoms)

include full in
theorem mixed_result :
    ((∃ p, Realizes cs p) ↔
      ∃ r, (stereoProduceM atoms cs).out = some r ∧ (∃! x, States r x) ∧
        ∀ x, States r x → Realizes cs (decode x) ∧ ∀ i j, IsAlgebraic ℚ (decode x i j)) ∧
    (stereoProduceM atoms cs).steps ≤ stereoProduceCost atoms cs := by
  refine ⟨?_,stereoProduceM_bound _ _⟩
  rw [stereoProduceM_out]
  exact stereo_exact atoms cs full

variable (G : I → I → Prop) [DecidableRel G] (hands : List (Hand I)) (capped : Bool)

include full in
theorem graph_result :
    ((∃ p, Model G hands p ∧ (capped = true → ∃ H, Completion G p H)) ↔
      ∃ r, (graphProduceM G atoms hands capped).out = some r ∧ (∃! x, States r x) ∧
        ∀ x, States r x → Model G hands (sites x) ∧
          (capped = true → Completion G (sites x) (UniversalShell.caps (sites x) (rays x))) ∧
          ∀ i, IsAlgebraic ℚ (x i)) ∧
    (graphProduceM G atoms hands capped).steps ≤ graphProduceCost G atoms hands capped := by
  refine ⟨?_,graphProduceM_bound ..⟩
  rw [graphProduceM_out]
  exact graph_exact G atoms hands capped full

assert_kernel_only mixed_result
assert_kernel_only graph_result
assert_kernel_only censusM_spec
assert_kernel_only countShapesM_spec
assert_kernel_only unlabelled_count
assert_kernel_only flex_none
assert_kernel_only flex_some
assert_kernel_only Dual.search_iff_stable
assert_kernel_only Dual.failure_witness
assert_kernel_only Probe.result
assert_kernel_only Probe.search_fails
assert_kernel_only Adam.Fixture.control
assert_kernel_only Stress.positive_elimination

#guard (extract ([] : List Empty) .top).isSome
#guard (extract ([] : List Empty) .bot).isNone
#guard countShapes ([] : List Empty) [] == some 1
#guard (census ([] : List Empty) .bot).isEmpty
#guard verify ([] : List Empty) .top []
#guard !(verify ([] : List Empty) .bot [])

end TetraStereo.Combinatorics.Universal.Choice
