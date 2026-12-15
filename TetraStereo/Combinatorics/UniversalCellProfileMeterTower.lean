import TetraStereo.Combinatorics.UniversalCellProfile

/-!
# Arithmetic RAM work for the vertical derivative tower

Expressions are immutable. A product rule can retain an existing factor
by reference. Each degree test traverses that entire factor afresh.
Conditional continuations charge the chosen derivative branch, including
each new syntax node. The derivative lists and the Boolean tree charge
the prefix copied at each append, even for repeated expressions.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Work HexagonCage.Runtime

variable {α : Type}

def degreeM : Expr (Option α) → Meter ℕ
  | .var none => unitOp 1
  | .var (some _) | .rat _ => unitOp 0
  | .add a b | .sub a b => (degreeM a).both (degreeM b) max
  | .mul a b => (degreeM a).both (degreeM b) (· + ·)

@[simp] theorem degreeM_out (e : Expr (Option α)) : (degreeM e).out = degree e := by
  induction e with
  | var i => cases i <;> rfl
  | rat => rfl
  | add | sub | mul => simp_all only [degreeM,Meter.both,degree]

theorem degreeM_steps (e : Expr (Option α)) : (degreeM e).steps = exprNodes e := by
  induction e with
  | var i => cases i <;> rfl
  | rat => rfl
  | add | sub | mul => simp_all only [degreeM,Meter.both,exprNodes]

def diffM : Expr (Option α) → Meter (Expr (Option α))
  | .var none => unitOp 1
  | .var (some _) | .rat _ => unitOp 0
  | .add a b => (diffM a).both (diffM b) Expr.add
  | .sub a b => (diffM a).both (diffM b) Expr.sub
  | .mul a b =>
    (degreeM a).next fun da =>
      if da = 0 then (diffM b).localOp (Expr.mul a)
      else (degreeM b).next fun db =>
        if db = 0 then (diffM a).localOp (fun d => Expr.mul d b)
        else ((diffM a).localOp (fun d => Expr.mul d b)).both
          ((diffM b).localOp (Expr.mul a)) Expr.add

def diffCost : Expr (Option α) → ℕ
  | .var _ | .rat _ => 1
  | .add a b | .sub a b => diffCost a + diffCost b + 1
  | .mul a b =>
    exprNodes a +
      (if degree a = 0 then diffCost b + 1
       else exprNodes b +
         (if degree b = 0 then diffCost a + 1
          else diffCost a + 1 + (diffCost b + 1) + 1) + 1) + 1

@[simp] theorem diffM_out (e : Expr (Option α)) : (diffM e).out = diff e := by
  induction e with
  | var i => cases i <;> rfl
  | rat => rfl
  | add | sub => simp_all only [diffM,diff,Meter.both]
  | mul a b ha hb =>
    simp only [diffM,diff,Meter.next,degreeM_out]
    split_ifs <;> simp only [Meter.localOp,Meter.both,ha,hb]

theorem diffM_steps (e : Expr (Option α)) : (diffM e).steps = diffCost e := by
  induction e with
  | var i => cases i <;> rfl
  | rat => rfl
  | add | sub => simp_all only [diffM,diffCost,Meter.both]
  | mul a b ha hb =>
    simp only [diffM,diffCost,Meter.next,degreeM_steps,degreeM_out]
    split_ifs <;> simp only [Meter.localOp,Meter.both,ha,hb]

theorem derivatives_length (n : ℕ) (e : Expr (Option α)) :
    (derivatives n e).length = n + 1 := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => rw [derivatives,List.length_append,ih]; rfl

def derivativesM : ℕ → Expr (Option α) → Meter (List (Expr (Option α)))
  | 0, e => unitOp [e]
  | n+1, e => (diffM e).next fun d => append (derivativesM n d) (unitOp [e])

def derivativesCost : ℕ → Expr (Option α) → ℕ
  | 0, _ => 1
  | n+1, e => diffCost e + (derivativesCost n (diff e) + 1 + (n+1) + 1) + 1

@[simp] theorem derivativesM_out (n : ℕ) (e : Expr (Option α)) :
    (derivativesM n e).out = derivatives n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    simp only [derivativesM,Meter.next,append,unitOp,diffM_out,ih,derivatives]

theorem derivativesM_steps (n : ℕ) (e : Expr (Option α)) :
    (derivativesM n e).steps = derivativesCost n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    simp only [derivativesM,Meter.next,append,unitOp,diffM_out,diffM_steps,ih,
      derivativesM_out,derivatives_length,derivativesCost]

def towerM : Formula (Option α) → Meter (List (Expr (Option α)))
  | .top | .bot => unitOp []
  | .lt a b | .le a b | .eq a b =>
    (unitOp (Expr.sub a b)).next fun e => (degreeM e).next fun n => derivativesM n e
  | .and f g | .or f g => append (towerM f) (towerM g)
  | .not f => (towerM f).localOp id

def towerCost : Formula (Option α) → ℕ
  | .top | .bot => 1
  | .lt a b | .le a b | .eq a b =>
    let e := Expr.sub a b
    1 + (exprNodes e + derivativesCost (degree e) e + 1) + 1
  | .and f g | .or f g => towerCost f + towerCost g + (tower f).length + 1
  | .not f => towerCost f + 1

@[simp] theorem towerM_out (f : Formula (Option α)) : (towerM f).out = tower f := by
  induction f <;> simp_all only [towerM,tower,unitOp,Meter.next,Meter.localOp,append,
    degreeM_out,derivativesM_out,id]

theorem towerM_steps (f : Formula (Option α)) : (towerM f).steps = towerCost f := by
  induction f <;> simp_all only [towerM,towerCost,unitOp,Meter.next,Meter.localOp,append,
    degreeM_out,degreeM_steps,derivativesM_steps,towerM_out]

assert_kernel_only degreeM_out
assert_kernel_only degreeM_steps
assert_kernel_only diffM_out
assert_kernel_only diffM_steps
assert_kernel_only derivativesM_out
assert_kernel_only derivativesM_steps
assert_kernel_only towerM_out
assert_kernel_only towerM_steps

end TetraStereo.Combinatorics.Universal.Cell
