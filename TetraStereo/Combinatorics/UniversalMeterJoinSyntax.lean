import TetraStereo.Combinatorics.UniversalMeterDecide
import TetraStereo.Combinatorics.UniversalJoin

/-!
# Sparse elimination work for syntax, scopes and substitutions

The cost model is the eager exact-arithmetic RAM of HexagonRuntimeMeter.
A syntax constructor stores child references. A variable lookup can
therefore share an arbitrarily large replacement. Later traversals pay
for every occurrence, including repeated visits to shared subtrees.
A scope is a list with repetitions. List concatenation copies its left
prefix and membership scans the full list.
-/
namespace TetraStereo.Combinatorics.Universal.Work
open HexagonCage.Runtime
variable {α : Type}

def varsEM : Expr α → Meter (List α)
  | .var i => unitOp [i]
  | .rat _ => unitOp []
  | .add a b | .sub a b | .mul a b => append (varsEM a) (varsEM b)

def varsM : Formula α → Meter (List α)
  | .top | .bot => unitOp []
  | .eq a b | .lt a b | .le a b => append (varsEM a) (varsEM b)
  | .and f g | .or f g => append (varsM f) (varsM g)
  | .not f => (varsM f).localOp id

def scopeM (fs : List (Formula α)) := concatMap fs varsM

def varsECost : Expr α → ℕ
  | .var _ | .rat _ => 1
  | .add a b | .sub a b | .mul a b => varsECost a + varsECost b + (Join.varsE a).length + 1

def varsCost : Formula α → ℕ
  | .top | .bot => 1
  | .eq a b | .lt a b | .le a b => varsECost a + varsECost b + (Join.varsE a).length + 1
  | .and f g | .or f g => varsCost f + varsCost g + (Join.vars f).length + 1
  | .not f => varsCost f + 1

def scopeCost (fs : List (Formula α)) := cells fs (fun f => varsCost f + (Join.vars f).length)

@[simp] theorem varsEM_out (e : Expr α) : (varsEM e).out = Join.varsE e := by
  induction e <;> simp_all only [varsEM,Join.varsE,unitOp,append]

@[simp] theorem varsM_out (f : Formula α) : (varsM f).out = Join.vars f := by
  induction f <;> simp_all only [varsM,Join.vars,unitOp,append,varsEM_out,Meter.localOp,id]

@[simp] theorem scopeM_out (fs : List (Formula α)) : (scopeM fs).out = Join.scope fs := by
  simp only [scopeM,concatMap,varsM_out,Join.scope]

theorem varsEM_steps (e : Expr α) : (varsEM e).steps = varsECost e := by
  induction e <;> simp_all only [varsEM,varsECost,unitOp,append,varsEM_out]

theorem varsM_steps (f : Formula α) : (varsM f).steps = varsCost f := by
  induction f <;> simp_all only [varsM,varsCost,unitOp,append,varsEM_out,varsM_out,
    varsEM_steps,Meter.localOp]

theorem scopeM_steps (fs : List (Formula α)) : (scopeM fs).steps = scopeCost fs := by
  simp only [scopeM,concatMap,varsM_steps,varsM_out,scopeCost]

def substEM (a : α → Meter (Expr α)) : Expr α → Meter (Expr α)
  | .var i => a i
  | .rat q => unitOp (.rat q)
  | .add l r => (substEM a l).both (substEM a r) Expr.add
  | .sub l r => (substEM a l).both (substEM a r) Expr.sub
  | .mul l r => (substEM a l).both (substEM a r) Expr.mul

def substFM (a : α → Meter (Expr α)) : Formula α → Meter (Formula α)
  | .top => unitOp .top
  | .bot => unitOp .bot
  | .eq l r => (substEM a l).both (substEM a r) Formula.eq
  | .lt l r => (substEM a l).both (substEM a r) Formula.lt
  | .le l r => (substEM a l).both (substEM a r) Formula.le
  | .and l r => (substFM a l).both (substFM a r) Formula.and
  | .or l r => (substFM a l).both (substFM a r) Formula.or
  | .not l => (substFM a l).localOp Formula.not

@[simp] theorem substEM_out (a : α → Meter (Expr α)) (e : Expr α) :
    (substEM a e).out = Join.substE (fun i => (a i).out) e := by
  induction e <;> simp_all only [substEM,Join.substE,unitOp,Meter.both]

@[simp] theorem substFM_out (a : α → Meter (Expr α)) (f : Formula α) :
    (substFM a f).out = Join.substF (fun i => (a i).out) f := by
  induction f <;> simp_all only [substFM,Join.substF,unitOp,Meter.both,Meter.localOp,substEM_out]

theorem substEM_steps {a : α → Meter (Expr α)} {fee : ℕ} (h : ∀ i, (a i).steps = fee+1)
    (e : Expr α) :
    (substEM a e).steps = exprNodes e + (Join.varsE e).length * fee := by
  induction e <;> simp_all only [substEM,Join.varsE,exprNodes,unitOp,Meter.both,
    List.length_append,List.length_cons,List.length_nil,Nat.add_mul,Nat.zero_mul,Nat.one_mul] <;> omega

theorem substFM_steps {a : α → Meter (Expr α)} {fee : ℕ} (h : ∀ i, (a i).steps = fee+1)
    (f : Formula α) :
    (substFM a f).steps = formulaNodes f + (Join.vars f).length * fee := by
  induction f <;> simp_all only [substFM,Join.vars,formulaNodes,unitOp,Meter.both,Meter.localOp,
    substEM_steps h,List.length_append,List.length_nil,Nat.add_mul,Nat.zero_mul] <;> omega

variable [DecidableEq α]

def memM (i : α) (xs : List α) := forAny xs (fun j => unitOp (decide (i = j)))

@[simp] theorem memM_out (i : α) (xs : List α) : (memM i xs).out = decide (i ∈ xs) := by
  rw [Bool.eq_iff_iff]
  simp [memM,forAny,unitOp]

theorem memM_steps (i : α) (xs : List α) : (memM i xs).steps = loop xs.length 1 := by
  simp only [memM,forAny,unitOp,cells_const]

/-- Keep the last occurrence, as in List.dedup. Scan the original
suffix so the cost depends only on the length before deduplication. -/
def dedupM : List α → Meter (List α)
  | [] => unitOp []
  | x::xs => (memM x xs).both (dedupM xs) fun present ys => if present then ys else x::ys

@[simp] theorem dedupM_out (xs : List α) : (dedupM xs).out = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp [dedupM,Meter.both,ih,h,List.dedup_cons_of_mem h]
    simp [dedupM,Meter.both,ih,h,List.dedup_cons_of_notMem h]

theorem dedupM_steps (xs : List α) : (dedupM xs).steps = xs.length^2 + xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [dedupM,Meter.both,memM_steps,loop,ih,List.length_cons]
    ring

assert_kernel_only scopeM_out
assert_kernel_only scopeM_steps
assert_kernel_only substFM_out
assert_kernel_only substFM_steps
assert_kernel_only dedupM_out
assert_kernel_only dedupM_steps

end TetraStereo.Combinatorics.Universal.Work
