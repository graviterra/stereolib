import TetraStereo.Combinatorics.UniversalMeterJoinSyntax

/-!
# Work for a sparse scalar projection

Try the same first usable equation as Join.choosePivot. A left-hand
variable triggers a complete right-hand scope scan regardless of whether
its label matches. Stop at the first success. Direct substitution then
costs one step per syntax node. Otherwise the same bucket pays the full
general stageCost. No general elimination work is charged on a direct hit.
-/
namespace TetraStereo.Combinatorics.Universal.Work
open HexagonCage.Runtime
variable {α : Type}

def togetherM (fs : List (Formula α)) : Meter (Formula α) :=
  foldM .top Formula.and unitOp fs

@[simp] theorem togetherM_out (fs : List (Formula α)) :
    (togetherM fs).out = Join.together fs := by
  simp [togetherM,foldM_out,Join.together,Formula.all,unitOp]

theorem togetherM_steps (fs : List (Formula α)) :
    (togetherM fs).steps = loop fs.length 1 := by
  simp only [togetherM,foldM_steps,unitOp,cells_const]

variable [DecidableEq α]

def directM (i : α) : Formula α → Meter (Option (Expr α))
  | .eq (.var j) e => ((varsEM e).next (memM i)).localOp fun b =>
    if i = j ∧ b = false then some e else none
  | _ => unitOp none

def directCost : Formula α → ℕ
  | .eq (.var _) e => varsECost e + loop (Join.varsE e).length 1 + 1 + 1
  | _ => 1

@[simp] theorem directM_out (i : α) (f : Formula α) : (directM i f).out = Join.pivot i f := by
  cases f with
  | eq a b => cases a <;> simp [directM,Join.pivot,Meter.next,Meter.localOp,unitOp]
  | _ => rfl

theorem directM_steps (i : α) (f : Formula α) : (directM i f).steps = directCost f := by
  cases f with
  | eq a b => cases a <;> simp only [directM,directCost,Meter.next,Meter.localOp,
      unitOp,varsEM_steps,varsEM_out,memM_steps]
  | _ => rfl

def chooseDirectM (i : α) : List (Formula α) → Meter (Option (Expr α))
  | [] => unitOp none
  | f::fs => (directM i f).next fun
    | some e => unitOp (some e)
    | none => chooseDirectM i fs

def chooseDirectCost (i : α) : List (Formula α) → ℕ
  | [] => 1
  | f::fs => directCost f + (match Join.pivot i f with
    | some _ => 1
    | none => chooseDirectCost i fs) + 1

@[simp] theorem chooseDirectM_out (i : α) (fs : List (Formula α)) :
    (chooseDirectM i fs).out = Join.choosePivot i fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [chooseDirectM,Join.choosePivot,Meter.next,directM_out]
    cases Join.pivot i f
    · exact ih
    rfl

theorem chooseDirectM_steps (i : α) (fs : List (Formula α)) :
    (chooseDirectM i fs).steps = chooseDirectCost i fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [chooseDirectM,chooseDirectCost,Meter.next,directM_steps,directM_out]
    cases Join.pivot i f <;> simp only [ih,unitOp]

def assignM (i : α) (e : Expr α) := fun j => unitOp (Function.update Expr.var i e j)

theorem assignM_steps (i : α) (e : Expr α) (f : Formula α) :
    (substFM (assignM i e) f).steps = formulaNodes f := by
  simpa using substFM_steps (a := assignM i e) (fee := 0) (fun _ => rfl) f

def projectBucketM (i : α) (fs : List (Formula α)) :=
  (chooseDirectM i fs).next fun p => (togetherM fs).next fun f =>
    match p with
    | none => eliminateM i f
    | some e => substFM (assignM i e) f

def bucketCost (i : α) (fs : List (Formula α)) :=
  chooseDirectCost i fs + (loop fs.length 1 + (match Join.choosePivot i fs with
    | none => stageCost i (Join.together fs)
    | some _ => formulaNodes (Join.together fs)) + 1) + 1

@[simp] theorem projectBucketM_out (i : α) (fs : List (Formula α)) :
    (projectBucketM i fs).out = Join.projectBucket i fs := by
  simp only [projectBucketM,Join.projectBucket,Meter.next,chooseDirectM_out,togetherM_out]
  cases Join.choosePivot i fs
  · exact eliminateM_out _ _
  exact substFM_out _ _

theorem projectBucketM_steps (i : α) (fs : List (Formula α)) :
    (projectBucketM i fs).steps = bucketCost i fs := by
  simp only [projectBucketM,bucketCost,Meter.next,chooseDirectM_out,chooseDirectM_steps,
    togetherM_out,togetherM_steps]
  cases Join.choosePivot i fs <;> simp only [eliminateM_steps,assignM_steps]

assert_kernel_only togetherM_steps
assert_kernel_only chooseDirectM_steps
assert_kernel_only assignM_steps
assert_kernel_only projectBucketM_out
assert_kernel_only projectBucketM_steps

end TetraStereo.Combinatorics.Universal.Work
