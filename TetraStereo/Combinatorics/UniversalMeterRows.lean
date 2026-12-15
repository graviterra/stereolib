import TetraStereo.Combinatorics.UniversalMeterBasic
import TetraStereo.Combinatorics.UniversalDecide

/-!
# Metering expansion, sign rows, and final rational checking

The meter uses eager evaluation. Each expression evaluation and
rational comparison costs one step per visited syntax node including
the descendants. Expansion additionally charges the coefficient-list
operations. An atom expands its difference once, sharing the resulting
list between the allowed signs. A row product traverses the right
family once per left row, copies the left row at each join, and
charges concatenation of the families of resulting rows.
-/

namespace TetraStereo.Combinatorics.Universal.Work

open HexagonCage.Runtime

variable {α : Type}

def evalQM (ρ : α → ℚ) : Expr α → Meter ℚ
  | .var i => unitOp (ρ i)
  | .rat q => unitOp q
  | .add a b => (evalQM ρ a).both (evalQM ρ b) (· + ·)
  | .sub a b => (evalQM ρ a).both (evalQM ρ b) (· - ·)
  | .mul a b => (evalQM ρ a).both (evalQM ρ b) (· * ·)

def checkM (ρ : α → ℚ) : Formula α → Meter Bool
  | .top => unitOp true
  | .bot => unitOp false
  | .lt a b => (evalQM ρ a).both (evalQM ρ b) fun x y => decide (x < y)
  | .le a b => (evalQM ρ a).both (evalQM ρ b) fun x y => decide (x ≤ y)
  | .eq a b => (evalQM ρ a).both (evalQM ρ b) fun x y => decide (x = y)
  | .and a b => (checkM ρ a).and (checkM ρ b)
  | .or a b => (checkM ρ a).or (checkM ρ b)
  | .not a => (checkM ρ a).localOp Bool.not

@[simp] theorem evalQM_out (ρ : α → ℚ) (a : Expr α) : (evalQM ρ a).out = a.evalQ ρ := by
  induction a <;> simp_all only [evalQM,unitOp,Meter.both,Expr.evalQ]

@[simp] theorem checkM_out (ρ : α → ℚ) (f : Formula α) : (checkM ρ f).out = f.check ρ := by
  induction f <;> simp_all only [checkM,unitOp,Meter.and,Meter.or,Meter.both,
    Meter.localOp,Formula.check,evalQM_out]

def exprNodes : Expr α → ℕ
  | .var _ | .rat _ => 1
  | .add a b | .sub a b | .mul a b => exprNodes a + exprNodes b + 1

def formulaNodes : Formula α → ℕ
  | .top | .bot => 1
  | .lt a b | .le a b | .eq a b => exprNodes a + exprNodes b + 1
  | .and a b | .or a b => formulaNodes a + formulaNodes b + 1
  | .not a => formulaNodes a + 1

theorem evalQM_steps (ρ : α → ℚ) (e : Expr α) : (evalQM ρ e).steps = exprNodes e := by
  induction e <;> simp_all only [evalQM,exprNodes,unitOp,Meter.both]

theorem checkM_steps (ρ : α → ℚ) (f : Formula α) : (checkM ρ f).steps = formulaNodes f := by
  induction f <;> simp_all only [checkM,formulaNodes,unitOp,Meter.and,Meter.or,Meter.both,
    Meter.localOp,evalQM_steps]

def pairsM (a b : List (Conditions α)) : Meter (List (Conditions α)) :=
  concatMap a fun x => emit b fun y => append (unitOp x) (unitOp y)

@[simp] theorem pairsM_out (a b : List (Conditions α)) : (pairsM a b).out = pairs a b := rfl

theorem pairsM_steps (a b : List (Conditions α)) :
    (pairsM a b).steps = cells a (fun x => loop b.length (x.length+3) + b.length) := by
  simp only [pairsM,concatMap,emit,append,unitOp,List.length_map]
  congr 1
  funext x
  rw [cells_const,show 1+1+x.length+1 = x.length+3 by omega]

def joinRowsM (product : Bool) (a b : Meter (List (Conditions α))) :=
  if product then (a.both b Prod.mk).next fun z => pairsM z.1 z.2
  else append a b

@[simp] theorem joinRowsM_out (product : Bool) (a b : Meter (List (Conditions α))) :
    (joinRowsM product a b).out = if product then pairs a.out b.out else a.out ++ b.out := by
  cases product <;> rfl

theorem joinRowsM_steps (product : Bool) (a b : Meter (List (Conditions α))) :
    (joinRowsM product a b).steps =
      if product then a.steps+b.steps+1+(pairsM a.out b.out).steps+1
      else a.steps+b.steps+a.out.length+1 := by
  cases product <;> rfl

variable [DecidableEq α] (i : α)

def expandM : Expr α → Meter (UP α)
  | .var j => unitOp (if j = i then [0,1] else [.var j])
  | .rat q => unitOp [.rat q]
  | .add a b => ((expandM a).both (expandM b) Prod.mk).next fun z => plusM z.1 z.2
  | .sub a b => ((expandM a).both (expandM b) Prod.mk).next fun z => minusM z.1 z.2
  | .mul a b => ((expandM a).both (expandM b) Prod.mk).next fun z => timesM z.1 z.2

@[simp] theorem expandM_out (e : Expr α) : (expandM i e).out = expand i e := by
  induction e <;> simp_all only [expandM,expand,unitOp,Meter.next,Meter.both,
    plusM_out,minusM_out,timesM_out]

def atomRowsM (a b : Expr α) (ks : List ℤ) : Meter (List (Conditions α)) :=
  (expandM i (.sub a b)).next fun p => emit ks fun k => unitOp [(p,k)]

@[simp] theorem atomRowsM_out (a b : Expr α) (ks : List ℤ) :
    (atomRowsM i a b ks).out = atomRows i a b ks := by
  simp only [atomRowsM,Meter.next,emit,unitOp,expandM_out,atomRows]

theorem atomRowsM_steps (a b : Expr α) (ks : List ℤ) :
    (atomRowsM i a b ks).steps = (expandM i (.sub a b)).steps + loop ks.length 1 + 1 := by
  simp only [atomRowsM,Meter.next,emit,unitOp,cells_const]

def rowsM : Formula α → Bool → Meter (List (Conditions α))
  | .top, b => unitOp (if b then [[]] else [])
  | .bot, b => unitOp (if b then [] else [[]])
  | .lt a c, b => atomRowsM i a c (if b then [-1] else [0,1])
  | .le a c, b => atomRowsM i a c (if b then [-1,0] else [1])
  | .eq a c, b => atomRowsM i a c (if b then [0] else [-1,1])
  | .and a c, b => joinRowsM b (rowsM a b) (rowsM c b)
  | .or a c, b => joinRowsM (!b) (rowsM a b) (rowsM c b)
  | .not a, b => (rowsM a (!b)).localOp id

@[simp] theorem rowsM_out (f : Formula α) (b : Bool) :
    (rowsM i f b).out = rows i f b := by
  induction f generalizing b <;> cases b <;>
    simp_all only [rowsM,rows,unitOp,Meter.localOp,id,atomRowsM_out,joinRowsM_out,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false]

assert_kernel_only evalQM_out
assert_kernel_only checkM_out
assert_kernel_only evalQM_steps
assert_kernel_only checkM_steps
assert_kernel_only pairsM_out
assert_kernel_only pairsM_steps
assert_kernel_only joinRowsM_out
assert_kernel_only joinRowsM_steps
assert_kernel_only expandM_out
assert_kernel_only atomRowsM_out
assert_kernel_only atomRowsM_steps
assert_kernel_only rowsM_out

end TetraStereo.Combinatorics.Universal.Work
