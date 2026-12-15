import TetraStereo.Combinatorics.UniversalMeterJoinStep

/-!
# End-to-end work for overlap elimination

The recurrence follows the actual residual factors after each left-to-right
step. A supplied elimination order pays only for its steps and the final
conjunction and evaluation. The automatic order also pays for extracting
all variable occurrences and deduplicating their list.
-/
namespace TetraStereo.Combinatorics.Universal.Work
open HexagonCage.Runtime
variable {α : Type} [DecidableEq α]

def residualM : List α → List (Formula α) → Meter (List (Formula α))
  | [], fs => unitOp fs
  | i::xs, fs => (stepM i fs).next (residualM xs)

def residualCost : List α → List (Formula α) → ℕ
  | [], _ => 1
  | i::xs, fs => stepCost i fs + residualCost xs (Join.step i fs) + 1

@[simp] theorem residualM_out (xs : List α) (fs : List (Formula α)) :
    (residualM xs fs).out = Join.residual xs fs := by
  induction xs generalizing fs with
  | nil => rfl
  | cons i xs ih =>
    simp only [residualM,Meter.next,stepM_out,ih]
    rfl

theorem residualM_steps (xs : List α) (fs : List (Formula α)) :
    (residualM xs fs).steps = residualCost xs fs := by
  induction xs generalizing fs <;>
    simp_all only [residualM,residualCost,Meter.next,stepM_out,stepM_steps,unitOp]

def solveM (xs : List α) (fs : List (Formula α)) :=
  ((residualM xs fs).next togetherM).next (checkM (fun _ => 0))

def solveCost (xs : List α) (fs : List (Formula α)) :=
  let rows := Join.residual xs fs
  residualCost xs fs + loop rows.length 1 + 1 + formulaNodes (Join.together rows) + 1

@[simp] theorem solveM_out (xs : List α) (fs : List (Formula α)) :
    (solveM xs fs).out = Join.solve xs fs := by
  simp only [solveM,Meter.next,checkM_out,togetherM_out,residualM_out,Join.solve]

theorem solveM_steps (xs : List α) (fs : List (Formula α)) :
    (solveM xs fs).steps = solveCost xs fs := by
  simp only [solveM,Meter.next,checkM_steps,togetherM_out,togetherM_steps,
    residualM_out,residualM_steps,solveCost]

def decideJoinM (fs : List (Formula α)) :=
  ((scopeM fs).next dedupM).next fun xs => solveM xs fs

def joinWork (fs : List (Formula α)) :=
  let names := Join.scope fs
  scopeCost fs + (names.length^2 + names.length + 1) + 1 + solveCost names.dedup fs + 1

@[simp] theorem decideJoinM_out (fs : List (Formula α)) :
    (decideJoinM fs).out = Join.decideJoin fs := by
  simp only [decideJoinM,Join.decideJoin,Meter.next,scopeM_out,dedupM_out,solveM_out]

theorem decideJoinM_steps (fs : List (Formula α)) :
    (decideJoinM fs).steps = joinWork fs := by
  simp only [decideJoinM,joinWork,Meter.next,scopeM_steps,scopeM_out,
    dedupM_steps,dedupM_out,solveM_steps]

theorem decideJoinM_spec (fs : List (Formula α)) :
    ((decideJoinM fs).out = true ↔ ∃ σ, ∀ f ∈ fs, f.Holds σ) ∧
    (decideJoinM fs).steps = joinWork fs :=
  ⟨by rw [decideJoinM_out,Join.decideJoin_iff],decideJoinM_steps fs⟩

/-- A small calibration. The same contradictory triple as in Join.three_relations.
Both orders use only direct equations, yet their costs differ. The
automatic order also pays for scope extraction and deduplication. -/
theorem three_relations_work :
    let a : Formula ℕ := .eq (.var 0) (.var 1)
    let b : Formula ℕ := .eq (.var 1) 0
    let c : Formula ℕ := .eq (.var 0) 1
    (solveM [0,1] [a,b,c]).out = false ∧ (solveM [0,1] [a,b,c]).steps = 313 ∧
    (solveM [1,0] [a,b,c]).out = false ∧ (solveM [1,0] [a,b,c]).steps = 289 ∧
    (decideJoinM [a,b,c]).out = false ∧ (decideJoinM [a,b,c]).steps = 332 := by
  decide +kernel

assert_kernel_only three_relations_work
assert_kernel_only residualM_out
assert_kernel_only residualM_steps
assert_kernel_only solveM_out
assert_kernel_only solveM_steps
assert_kernel_only decideJoinM_out
assert_kernel_only decideJoinM_steps
assert_kernel_only decideJoinM_spec

end TetraStereo.Combinatorics.Universal.Work
