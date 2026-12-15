import TetraStereo.Combinatorics.UniversalIdentifiability
import TetraStereo.Combinatorics.UniversalDistinct
import TetraStereo.Combinatorics.UniversalDiamondBalance
import TetraStereo.Combinatorics.UniversalMeterHybrid
import TetraStereo.Combinatorics.UniversalMeterJoin
import TetraStereo.Combinatorics.UniversalMeterStereo
import TetraStereo.Combinatorics.UniversalNoCoverGaps
import TetraStereo.Combinatorics.UniversalQuadratic
import TetraStereo.Combinatorics.UniversalQuantified
import TetraStereo.Combinatorics.UniversalShoulders
import TetraStereo.Combinatorics.UniversalStereoExample
import TetraStereo.Combinatorics.UniversalSymmetry
import TetraStereo.Combinatorics.UniversalVacancy
import TetraStereo.Combinatorics.UniversalWordLaw

/-!
# Common realization on arbitrary finite ring systems

Focused proof entry point. The theorems refer to the specified geometric
models, fixed priority inputs and the stated arithmetic RAM. No empirical
energy, persistence, nomenclature or external source claim is inferred.
-/
namespace TetraStereo.Combinatorics.Universal
open HexagonCage

/-- Three routes to the same answer for any finite graph. A successful
six-ring search may be used, but no cover is required. The direct graph
constraints are cubic or lower. The last route is quadratic and every
original solution extends uniquely to its auxiliary variables. -/
theorem graph_decision {I : Type} [Fintype I] [DecidableEq I]
    (G : I → I → Prop) [DecidableRel G] (atoms : List I)
    (hands : List (Hand I)) (capped : Bool) (full : ∀ i, i ∈ atoms) :
    let f := graphFormula G atoms hands capped
    let m := Work.hybridM G atoms hands capped
    f.Bounded 3 ∧ (Quadratic.lower f).Bounded 2 ∧
      (m.out = true ↔ ∃ p, Model G hands p ∧ (capped = true → ∃ H, Completion G p H)) ∧
      (m.out = true ↔ f.Sat) ∧ (m.out = true ↔ (Quadratic.lower f).Sat) ∧
      m.steps ≤ Work.hybridCost G atoms hands capped := by
  have h := Work.hybridM_spec G atoms hands capped full
  have g := graphFormula_sat_iff G atoms hands capped full
  have q := Quadratic.graph_quadratic G atoms hands capped full
  exact ⟨graphFormula_cubic ..,q.1,h.1,h.1.trans g.symm,h.1.trans q.2.symm,h.2⟩

assert_kernel_only graph_decision
assert_kernel_only Identification.identifiable_iff
assert_kernel_only Identification.disagreement_iff
assert_kernel_only Identification.reportM_spec
assert_kernel_only UniversalIndex.sturm_tarski
assert_kernel_only sample_iff
assert_kernel_only witness_iff
assert_kernel_only pivot_iff
assert_kernel_only eliminate_iff
assert_kernel_only project_iff
assert_kernel_only decideSat_iff
assert_kernel_only reject_iff
assert_kernel_only Join.message_scope
assert_kernel_only Join.residual_iff
assert_kernel_only Join.residual_order
assert_kernel_only Join.decideJoin_iff
assert_kernel_only Quadratic.unique_extension
assert_kernel_only graphFormula_sat_iff
assert_kernel_only hybrid_iff
assert_kernel_only UniversalShell.completion_exact
assert_kernel_only UniversalStereo.solve_iff
assert_kernel_only UniversalStereo.Example.common_realization_failure
assert_kernel_only Quantified.compile_iff
assert_kernel_only Quantified.robust_run_iff
assert_kernel_only Quantified.fixed_run_iff
assert_kernel_only Quantified.runM_spec
assert_kernel_only Runtime.runM_out
assert_kernel_only Runtime.runM_bound
assert_kernel_only Runtime.runM_found
assert_kernel_only Runtime.inventoryM_out
assert_kernel_only Runtime.inventoryM_auto
assert_kernel_only Work.one_nontrivial_call
assert_kernel_only Work.pivot_exact_calls
assert_kernel_only Work.decideSatM_spec
assert_kernel_only Work.hybridM_spec
assert_kernel_only Work.decideJoinM_spec
assert_kernel_only Work.stereoSolveM_spec
assert_kernel_only Work.stereoCheckM_spec
assert_kernel_only Overlap.word_law
assert_kernel_only Overlap.forced_last
assert_kernel_only Overlap.allE_iff
assert_kernel_only Overlap.threshold
assert_kernel_only NoCover.ring14_fallback
assert_kernel_only NoCover.ring14_minima
assert_kernel_only Vacancy.redundancy
assert_kernel_only Diamond.next_after_six
assert_kernel_only Diamond.certificate
assert_kernel_only Diamond.distinct_count
assert_kernel_only Diamond.Walk.balanced_period
assert_kernel_only Diamond.Walk.completed_symmetry
end TetraStereo.Combinatorics.Universal
