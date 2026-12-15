import TetraStereo.Combinatorics.UniversalMeterGraph
import TetraStereo.Combinatorics.UniversalMeterDecide

/-!
# End-to-end accounting on any finite adjacency relation

A successful fast query does no compilation or general elimination.
The fallback pays exactly one compilation and one general decision.
-/
namespace TetraStereo.Combinatorics.Universal.Work
open HexagonCage HexagonCage.Runtime
variable {I : Type}
  (G : I → I → Prop) [DecidableEq I] [DecidableRel G]
  (atoms : List I) (hands : List (Hand I)) (capped : Bool)

def feasibleM : Meter Bool :=
  (graphVarsM atoms).next fun xs =>
    (graphFormulaM G atoms hands capped).next fun f => decideSatM xs f

@[simp] theorem feasibleM_out :
    (feasibleM G atoms hands capped).out = feasible G atoms hands capped := by
  simp [feasibleM,feasible,Meter.next]

def fallbackCost :=
  graphVarsCost atoms.length + (graphFormulaCost atoms.length hands.length capped +
    work (graphVars atoms) (graphFormula G atoms hands capped) + 1) + 1

theorem feasibleM_bound :
    (feasibleM G atoms hands capped).steps ≤ fallbackCost G atoms hands capped := by
  simp only [feasibleM,fallbackCost,Meter.next,graphVarsM_steps,graphVarsM_out,
    graphFormulaM_out,decideSatM_steps]
  have h := graphFormulaM_bound G atoms hands capped
  omega

variable [Fintype I]

def hybridM : Meter Bool :=
  (fastM G atoms hands capped).next fun
    | some b => unitOp b
    | none => feasibleM G atoms hands capped

@[simp] theorem hybridM_out :
    (hybridM G atoms hands capped).out = hybrid G atoms hands capped := by
  simp only [hybridM,hybrid,Meter.next,fastM_out]
  cases fast G atoms hands capped with
  | none => exact feasibleM_out ..
  | some => rfl

theorem hybridM_steps :
    (hybridM G atoms hands capped).steps =
      (fastM G atoms hands capped).steps +
        (match fast G atoms hands capped with
         | some _ => 1
         | none => (feasibleM G atoms hands capped).steps) + 1 := by
  simp only [hybridM,Meter.next,fastM_out]
  cases fast G atoms hands capped <;> rfl

def hybridCost :=
  fastCost (Fintype.card I) atoms.length hands.length (freeCount G atoms) capped +
    (match fast G atoms hands capped with
     | some _ => 1
     | none => fallbackCost G atoms hands capped) + 1

theorem hybridM_spec (full : ∀ i, i ∈ atoms) :
    ((hybridM G atoms hands capped).out = true ↔
       ∃ p, Model G hands p ∧ (capped = true → ∃ H, Completion G p H)) ∧
      (hybridM G atoms hands capped).steps ≤ hybridCost G atoms hands capped := by
  refine ⟨by rw [hybridM_out,hybrid_iff G atoms hands capped full],?_⟩
  rw [hybridM_steps,hybridCost]
  have h := fastM_bound G atoms hands capped
  have k := feasibleM_bound G atoms hands capped
  cases fast G atoms hands capped <;> simp only <;> omega

assert_kernel_only hybridM_out
assert_kernel_only hybridM_steps
assert_kernel_only hybridM_spec
end TetraStereo.Combinatorics.Universal.Work
