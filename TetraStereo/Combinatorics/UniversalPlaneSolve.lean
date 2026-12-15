import TetraStereo.Combinatorics.UniversalPlaneDecision

/-!
# Combining the rational reconstruction, three-row and real decisions

The normalized observations retain every original specification. Try
the earlier rational solver's two early exits, then the three-row search.
Only the remaining cases use quantifier elimination. The cost expression
charges just the selected branches and includes the empty index type.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane
open HexagonCage.Runtime
open Atlas (Observations Feasible mirror trialM availableM inspectCost fastCost)

variable {n : ℕ} (O : Observations (Fin n)) (cs : List (Constraint (Fin n)))

private def tryRowsM : Meter (Option Bool) :=
  if hn : 0 < n then
    let o : Fin n := ⟨0,hn⟩
    (trialM o O cs).next fun pass =>
      if pass then unitOp (some true) else
        (availableM o O).localOp fun ready => if ready then some false else none
  else unitOp none

private theorem tryRowsM_hit {b : Bool} (e : (tryRowsM O cs).out = some b) :
    b = true ↔ Feasible O cs := by
  unfold tryRowsM at e
  split at e
  next hn =>
    let o : Fin n := ⟨0,hn⟩
    simp only [Meter.next,Meter.localOp,unitOp] at e
    split at e
    next yes =>
      obtain rfl := Option.some.inj e
      exact iff_of_true rfl (Atlas.trial_sound o O cs yes)
    next no =>
      split at e
      next sure =>
        obtain rfl := Option.some.inj e
        exact iff_of_false Bool.false_ne_true (mt (Atlas.trial_complete o O cs sure) no)
      contradiction
  contradiction

private theorem tryRowsM_steps : (tryRowsM O cs).steps ≤ fastCost n cs.length := by
  unfold tryRowsM
  split
  next hn =>
    let o : Fin n := ⟨0,hn⟩
    have a : (trialM o O cs).steps ≤ inspectCost n cs.length := Atlas.inspectM_steps ..
    have b := Atlas.availableM_steps o O
    unfold o at a b
    simp only [Meter.next,Meter.localOp,unitOp,Atlas.fastCost]
    split <;> dsimp only <;> omega
  simp only [unitOp,Atlas.fastCost]
  omega


def probeM : Meter (Option Bool) :=
  (unitOp (decide (0 < n))).next fun _ => tryRowsM O cs

theorem probeM_hit {b : Bool} (e : (probeM O cs).out = some b) :
    b = true ↔ Feasible O cs :=
  tryRowsM_hit O cs e

theorem probeM_steps : (probeM O cs).steps ≤ fastCost n cs.length + 2 := by
  have a := tryRowsM_steps O cs
  simp only [probeM,Meter.next,unitOp]
  omega

def solveM : Meter Bool :=
  (probeM (mirror O) cs).next fun result =>
    match result with
    | some b => unitOp b
    | none => rowsM (mirror O) cs

theorem solveM_iff : (solveM O cs).out = true ↔ Feasible O cs := by
  rw [← Atlas.mirror_iff]
  simp only [solveM,Meter.next]
  split
  · next b e => exact probeM_hit _ _ e
  exact rowsM_iff _ _

theorem solveM_five : (solveM O cs).out = true ↔
    ∃ T, (∀ i j d, O i j = some d → T i j = (d:ℝ)) ∧ ∃ b, Atlas.Oriented T cs b 5 :=
  (solveM_iff O cs).trans (Atlas.feasible_five O cs)

theorem same_decision : (solveM O cs).out = (Atlas.solveM O cs).out :=
  Bool.eq_iff_iff.mpr ((solveM_iff _ _).trans (Atlas.solveM_iff _ _).symm)

def solveCost :=
  fastCost n cs.length + 4 +
    if (probeM (mirror O) cs).out = none then rowsCost (mirror O) cs else 0

theorem solveM_steps : (solveM O cs).steps ≤ solveCost O cs := by
  have a := probeM_steps (mirror O) cs
  have b := rowsM_steps (mirror O) cs
  simp only [solveM,Meter.next,solveCost]
  cases (probeM (mirror O) cs).out <;> simp only [unitOp,if_true,reduceCtorEq,if_false] <;> omega

def lengthCost (n m : ℕ) := fastCost n m + 4 + (n + 3 + chooseCost n + Frame.coreCost n m 0)

theorem solveM_length (tri : HasTriangle (mirror O)) (short : ∀ c ∈ cs, Frame.IsLength c = true) :
    (solveM O cs).steps ≤ lengthCost n cs.length := by
  apply (solveM_steps O cs).trans
  rw [solveCost,rowsCost_length _ _ tri short,lengthCost]
  split <;> omega

theorem lengthCost_formula (n m : ℕ) :
    lengthCost n m = 12*n^3 + 1746*n^2 + 12*m*n^2 + 36*m*n + 224*n + 68*m + 72 := by
  unfold lengthCost Atlas.fastCost Atlas.inspectCost chooseCost Frame.coreCost
    Frame.restCost Frame.keysCost Frame.leafCost loop
  ring

assert_kernel_only probeM_hit
assert_kernel_only probeM_steps
assert_kernel_only solveM_iff
assert_kernel_only solveM_five
assert_kernel_only same_decision
assert_kernel_only solveM_steps
assert_kernel_only solveM_length
assert_kernel_only lengthCost_formula
end TetraStereo.Combinatorics.UniversalStereo.Plane
