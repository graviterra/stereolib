import TetraStereo.Combinatorics.UniversalChoiceMeter
import TetraStereo.Combinatorics.UniversalChoiceFlex
import TetraStereo.Combinatorics.UniversalCellCoverMeter

/-! # Arithmetic work for a path block and a second algebraic sample

Inside the path query the two copies of each observable are renamed
separately. The full formula produced by the path compiler contributes
to the subsequent elimination and to witness extraction.
-/

namespace TetraStereo.Combinatorics.Universal.Choice
open HexagonCage.Runtime Work Cell Energy.Scale
variable {α : Type}

def changesM (es : List (Expr α)) : Meter (Formula (α ⊕ α)) :=
  (Work.foldM .top Formula.and
    (fun e => (renameEM Sum.inl e).both (renameEM Sum.inr e) Formula.eq) es).localOp Formula.not

def changesCost (es : List (Expr α)) :=
  cells es (fun e => exprNodes e + exprNodes e + 1) + 1

@[simp] theorem changesM_out (es : List (Expr α)) : (changesM es).out = changes es := by
  simp only [changesM,Meter.localOp,foldM_out,Meter.both,renameEM_out,changes,Formula.all]

theorem changesM_steps (es : List (Expr α)) : (changesM es).steps = changesCost es := by
  simp only [changesM,Meter.localOp,foldM_steps,Meter.both,renameEM_steps,changesCost]

variable [DecidableEq α] (xs : List α) (f : Formula α)

def reachableM (i : α) : Meter (Formula (α ⊕ α)) :=
  (renameFM Sum.inl f).next fun g =>
    motionM (.inl i) xs g (Expr.var ∘ Sum.inl) (Expr.var ∘ Sum.inr)

def reachableCost (i : α) :=
  formulaNodes f + motionCost (Sum.inl i : α ⊕ α) xs (f.rename Sum.inl)
    (Expr.var ∘ Sum.inl) (Expr.var ∘ Sum.inr) + 1

@[simp] theorem reachableM_out (i : α) : (reachableM xs f i).out = reachable xs f i := by
  simp only [reachableM,Meter.next,renameFM_out,motionM_out,reachable]

theorem reachableM_steps (i : α) : (reachableM xs f i).steps = reachableCost xs f i := by
  simp only [reachableM,Meter.next,renameFM_steps,renameFM_out,motionM_steps,reachableCost]

variable (r : Record α) (condition : Formula (α ⊕ α))

def fromRecordM : Meter (Formula α) :=
  match xs with
  | [] => (renameFM (Sum.elim id id) condition).localOp f.and
  | i :: _ =>
    (((bindingsM r).next (renameFM Sum.inl)).both
      ((reachableM xs f i).localOp (·.and condition)) Formula.and).next (someFM xs i)

def fromRecordCost :=
  match xs with
  | [] => formulaNodes condition + 1
  | i :: _ =>
    bindingsCost r + formulaNodes (bindings r) + 1 + (reachableCost xs f i + 1) + 1 +
      someCost xs (((bindings r).rename Sum.inl).and ((reachable xs f i).and condition)) + 1

@[simp] theorem fromRecordM_out : (fromRecordM xs f r condition).out =
    fromRecord xs f r condition := by
  cases xs <;> simp only [fromRecordM,Meter.localOp,Meter.both,Meter.next,bindingsM_out,
    renameFM_out,reachableM_out,someFM_out,fromRecord]

theorem fromRecordM_steps :
    (fromRecordM xs f r condition).steps = fromRecordCost xs f r condition := by
  cases xs <;> simp only [fromRecordM,Meter.localOp,Meter.both,Meter.next,bindingsM_out,
    bindingsM_steps,renameFM_out,renameFM_steps,reachableM_out,reachableM_steps,
    someFM_steps,fromRecordCost]

def blockM := (unitOp Formula.top).next (fromRecordM xs f r)
def blockCost := 1 + fromRecordCost xs f r .top + 1

@[simp] theorem blockM_out : (blockM xs f r).out = block xs f r := by
  simp only [blockM,unitOp,Meter.next,fromRecordM_out,block]

theorem blockM_steps : (blockM xs f r).steps = blockCost xs f r := by
  simp only [blockM,unitOp,Meter.next,fromRecordM_steps,blockCost]

variable (es : List (Expr α))

def contrastM := (changesM es).next (fromRecordM xs f r)
def contrastCost := changesCost es + fromRecordCost xs f r (changes es) + 1

@[simp] theorem contrastM_out : (contrastM xs f r es).out = contrast xs f r es := by
  simp only [contrastM,Meter.next,changesM_out,fromRecordM_out,contrast]

theorem contrastM_steps : (contrastM xs f r es).steps = contrastCost xs f r es := by
  simp only [contrastM,Meter.next,changesM_out,changesM_steps,fromRecordM_steps,contrastCost]

def alternativeM := (contrastM xs f r es).next (produceM xs)
def alternativeCost := contrastCost xs f r es + produceCost xs (contrast xs f r es) + 1

@[simp] theorem alternativeM_out : (alternativeM xs f r es).out = alternative xs f r es := by
  simp only [alternativeM,Meter.next,contrastM_out,produceM_out,alternative,extract]

theorem alternativeM_steps : (alternativeM xs f r es).steps = alternativeCost xs f r es := by
  simp only [alternativeM,Meter.next,contrastM_out,contrastM_steps,produceM_steps,alternativeCost]

assert_kernel_only changesM_out
assert_kernel_only changesM_steps
assert_kernel_only reachableM_out
assert_kernel_only reachableM_steps
assert_kernel_only fromRecordM_out
assert_kernel_only fromRecordM_steps
assert_kernel_only blockM_out
assert_kernel_only blockM_steps
assert_kernel_only contrastM_out
assert_kernel_only contrastM_steps
assert_kernel_only alternativeM_out
assert_kernel_only alternativeM_steps

end TetraStereo.Combinatorics.Universal.Choice
