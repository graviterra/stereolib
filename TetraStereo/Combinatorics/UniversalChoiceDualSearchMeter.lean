import TetraStereo.Combinatorics.UniversalChoiceDualSearchMeterRows
import TetraStereo.Combinatorics.UniversalChoiceMeter
import TetraStereo.Combinatorics.UniversalMeterJoinSyntax

/-!
# Metered algebraic coefficient search and replay

Deduplicate the row list once and share it across the three conditions
and the coefficient routine. Costs cover construction, scalar universal
elimination and extraction or independent replay in arithmetic RAM
steps. The nominal and edge tables have constant-time lookup.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Dual

variable {I M α : Type}
open HexagonCage.Runtime Work

variable [DecidableEq I] [DecidableEq M]
  (atoms : List I) (ms : List M) (edges : M → I × I) (target : I × I)
  (s : ℚ) (a : M → ℚ) (b K : ℚ)

def prepareM : Meter (List M × Formula M) :=
  (dedupM ms).next fun ys =>
    let nominal := (addRowsM (fun m => .var m * .rat (a m)) ys).localOp
      (fun e => Formula.eq e (.rat b))
    let block := (addRowsM (fun m => .var (.inr m) * scalarSquare (edges m)) ys).localOp
      (fun e => Formula.le (.rat s * scalarSquare target) e)
    let scalar := block.next (forAtomsM atoms ms)
    let limits := (budgetM ys (.rat K)).both scalar Formula.and
    nominal.both limits (fun q r => (ys,q.and r))

def prepareCost :=
  let n := ms.dedup.length
  let block := Formula.le (.rat s * scalarSquare target)
    (addRows (fun m => .var (.inr m) * scalarSquare (edges m)) ms.dedup)
  let scalar := n + 1 + 1 + forAtomsCost atoms ms block + 1
  ms.length^2 + ms.length + 1 + (n + 1 + 1 + (budgetCost n + scalar + 1) + 1) + 1

@[simp] theorem prepareM_out :
    (prepareM atoms ms edges target s a b K).out =
      (ms.dedup,controlFormula atoms ms edges target s a b K) := by
  simp only [prepareM,Meter.next,Meter.both,Meter.localOp,dedupM_out,
    addRowsM_out,budgetM_out,forAtomsM_out,controlFormula,test]

theorem prepareM_steps :
    (prepareM atoms ms edges target s a b K).steps = prepareCost atoms ms edges target s := by
  simp only [prepareM,Meter.next,Meter.both,Meter.localOp,dedupM_out,dedupM_steps,
    addRowsM_out,addRowsM_steps,budgetM_steps,forAtomsM_steps,prepareCost]

def searchM :=
  (prepareM atoms ms edges target s a b K).next fun z => produceM z.1 z.2

def searchCost :=
  prepareCost atoms ms edges target s +
    produceCost ms.dedup (controlFormula atoms ms edges target s a b K) + 1

@[simp] theorem searchM_out :
    (searchM atoms ms edges target s a b K).out = search atoms ms edges target s a b K := by
  simp only [searchM,Meter.next,prepareM_out,produceM_out,search,extract]

theorem searchM_steps :
    (searchM atoms ms edges target s a b K).steps = searchCost atoms ms edges target s a b K := by
  simp only [searchM,Meter.next,prepareM_out,prepareM_steps,produceM_steps,searchCost]

variable (r : Record M)

def replayM :=
  (prepareM atoms ms edges target s a b K).next fun z => verifyM z.1 z.2 r

def replayCost :=
  prepareCost atoms ms edges target s +
    verifyCost ms.dedup (controlFormula atoms ms edges target s a b K) r + 1

@[simp] theorem replayM_out :
    (replayM atoms ms edges target s a b K r).out = replay atoms ms edges target s a b K r := by
  simp only [replayM,Meter.next,prepareM_out,verifyM_out,replay]

theorem replayM_steps :
    (replayM atoms ms edges target s a b K r).steps =
      replayCost atoms ms edges target s a b K r := by
  simp only [replayM,Meter.next,prepareM_out,prepareM_steps,verifyM_steps,replayCost]

assert_kernel_only prepareM_out
assert_kernel_only prepareM_steps
assert_kernel_only searchM_out
assert_kernel_only searchM_steps
assert_kernel_only replayM_out
assert_kernel_only replayM_steps

end TetraStereo.Combinatorics.Universal.Choice.Dual
