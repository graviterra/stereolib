import TetraStereo.Combinatorics.UniversalMeterJoinBucket

/-!
# Cost of one sparse elimination step

Scan the active bucket once and share its list between the emptiness
test, the separator computation and projection. A nonempty bucket needs
another scan for the untouched factors. Mask the projected syntax by
testing each variable against the full separator list with repetitions.
-/
namespace TetraStereo.Combinatorics.Universal.Work
open HexagonCage.Runtime
variable {α : Type} [DecidableEq α]

def scanM (on : Bool) (i : α) (fs : List (Formula α)) :=
  select fs fun f => ((varsM f).next (memM i)).localOp fun b => if on then b else !b

def scanCost (fs : List (Formula α)) :=
  cells fs (fun f => varsCost f + loop (Join.vars f).length 1 + 1 + 1)

@[simp] theorem scanM_active (i : α) (fs : List (Formula α)) :
    (scanM true i fs).out = Join.active i fs := by
  simp [scanM,select,Meter.localOp,Meter.next,Join.active]

@[simp] theorem scanM_untouched (i : α) (fs : List (Formula α)) :
    (scanM false i fs).out = Join.untouched i fs := by
  simp [scanM,select,Meter.localOp,Meter.next,Join.untouched]

theorem scanM_steps (on : Bool) (i : α) (fs : List (Formula α)) :
    (scanM on i fs).steps = scanCost fs := by
  simp only [scanM,select,Meter.localOp,Meter.next,varsM_out,varsM_steps,memM_steps,scanCost]

def maskM (xs : List α) (j : α) : Meter (Expr α) :=
  (memM j xs).localOp fun b => if b then .var j else .rat 0

@[simp] theorem maskM_out (xs : List α) (j : α) : (maskM xs j).out = Join.mask xs j := by
  simp [maskM,Meter.localOp,Join.mask]

theorem maskM_steps (xs : List α) (f : Formula α) :
    (substFM (maskM xs) f).steps = formulaNodes f + (Join.vars f).length * loop xs.length 1 :=
  substFM_steps (fun i => by simp only [maskM,Meter.localOp,memM_steps]) f

def separatorM (i : α) (bs : List (Formula α)) :=
  (scopeM bs).next fun xs => select xs fun j => unitOp (decide (j ≠ i))

@[simp] theorem separatorM_out (i : α) (fs : List (Formula α)) :
    (separatorM i (Join.active i fs)).out = Join.separator i fs := by
  simp only [separatorM,Meter.next,scopeM_out,select,unitOp,Join.separator]

theorem separatorM_steps (i : α) (bs : List (Formula α)) :
    (separatorM i bs).steps = scopeCost bs + loop (Join.scope bs).length 1 + 1 := by
  simp only [separatorM,Meter.next,scopeM_steps,scopeM_out,select,unitOp,cells_const]

def projectActiveM (i : α) (bs : List (Formula α)) :=
  (separatorM i bs).next fun xs => (projectBucketM i bs).next (substFM (maskM xs))

def messageCost (i : α) (fs : List (Formula α)) :=
  let bs := Join.active i fs
  let msg := Join.projectBucket i bs
  scopeCost bs + loop (Join.scope bs).length 1 + 1 +
    (bucketCost i bs + (formulaNodes msg + (Join.vars msg).length *
      loop (Join.separator i fs).length 1) + 1) + 1

@[simp] theorem projectActiveM_out (i : α) (fs : List (Formula α)) :
    (projectActiveM i (Join.active i fs)).out = Join.message i fs := by
  simp only [projectActiveM,Meter.next,separatorM_out,projectBucketM_out,
    substFM_out,maskM_out,Join.message]

theorem projectActiveM_steps (i : α) (fs : List (Formula α)) :
    (projectActiveM i (Join.active i fs)).steps = messageCost i fs := by
  simp only [projectActiveM,Meter.next,separatorM_out,separatorM_steps,projectBucketM_out,
    projectBucketM_steps,maskM_steps,messageCost]

def stepM (i : α) (fs : List (Formula α)) :=
  (scanM true i fs).next fun bs =>
    if bs.isEmpty then unitOp fs
    else (projectActiveM i bs).both (scanM false i fs) List.cons

def stepCost (i : α) (fs : List (Formula α)) :=
  scanCost fs + (if (Join.active i fs).isEmpty then 1 else messageCost i fs + scanCost fs + 1) + 1

@[simp] theorem stepM_out (i : α) (fs : List (Formula α)) :
    (stepM i fs).out = Join.step i fs := by
  simp only [stepM,Meter.next,scanM_active,Join.step]
  split <;> simp only [unitOp,Meter.both,projectActiveM_out,scanM_untouched]

theorem stepM_steps (i : α) (fs : List (Formula α)) :
    (stepM i fs).steps = stepCost i fs := by
  simp only [stepM,Meter.next,scanM_active,scanM_steps,stepCost]
  split <;> simp only [unitOp,Meter.both,projectActiveM_steps,scanM_steps]

assert_kernel_only scanM_steps
assert_kernel_only maskM_steps
assert_kernel_only projectActiveM_steps
assert_kernel_only stepM_out
assert_kernel_only stepM_steps

end TetraStereo.Combinatorics.Universal.Work
