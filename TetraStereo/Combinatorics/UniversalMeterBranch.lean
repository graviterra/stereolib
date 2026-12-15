import TetraStereo.Combinatorics.HexagonRuntimeMeter
import TetraStereo.Combinatorics.UniversalConst

/-!
# Work for coefficients and conditional programs

Arithmetic RAM as in HexagonRuntimeMeter. Constructor allocation and
an arithmetic operation on a fixed packet cost one step. Reusing a
subtree is a reference. Traversing a shared subtree twice costs twice.
A static test evaluates the expression eagerly, including both inputs
when one already contains parameters. A decided guard forces just its
selected continuation, an undecided guard forces both.
-/
namespace TetraStereo.Combinatorics.Universal.Work
open HexagonCage.Runtime
variable {α β γ δ : Type}

def valueM : Expr α → Meter (Option ℚ)
  | .var _ => unitOp none
  | .rat q => unitOp (some q)
  | .add a b => (valueM a).both (valueM b) fun x y => do return (← x) + (← y)
  | .sub a b => (valueM a).both (valueM b) fun x y => do return (← x) - (← y)
  | .mul a b => (valueM a).both (valueM b) fun x y => do return (← x) * (← y)

@[simp] theorem valueM_out (e : Expr α) : (valueM e).out = e.value? := by
  induction e <;> simp_all [valueM,Expr.value?,Meter.both,unitOp]

def packM (p : UP α) := emit p fun e =>
  (valueM e).localOp fun v => match v with
    | none => e
    | some q => Expr.rat q

@[simp] theorem packM_out (p : UP α) : (packM p).out = UP.pack p := by
  simp [packM,emit,Meter.localOp,UP.pack,Expr.pack]
  intro a _; cases a.value? <;> rfl

def bindM (t : Branch α β) (f : β → Meter (Branch α γ)) : Meter (Branch α γ) :=
  match t with
  | .leaf x => (f x).localOp id
  | .fork g u v => (bindM u f).both (bindM v f) (.fork g)

@[simp] theorem bindM_out (t : Branch α β) (f : β → Meter (Branch α γ)) :
    (bindM t f).out = t.bind (fun x => (f x).out) := by
  induction t <;> simp_all [bindM,Branch.bind,Meter.localOp,Meter.both]

def combineM (f : β → γ → δ) (x : Branch α β) (y : Branch α γ) :=
  bindM x fun a => bindM y fun b => unitOp (.leaf (f a b))

@[simp] theorem combineM_out (f : β → γ → δ) (x : Branch α β) (y : Branch α γ) :
    (combineM f x y).out = Branch.combine f x y := by
  simp [combineM,Branch.combine,unitOp]

/-- Choose visits every leaf, even when two leaves give the same result. -/
def chooseM (f : β → Meter (Formula α)) : Branch α β → Meter (Formula α)
  | .leaf x => (f x).localOp id
  | .fork g u v => (chooseM f u).both (chooseM f v) fun a b =>
      .or (.and g a) (.and (.not g) b)

@[simp] theorem chooseM_out (f : β → Meter (Formula α)) (t : Branch α β) :
    (chooseM f t).out = t.choose (fun x => (f x).out) := by
  induction t <;> simp_all [chooseM,Branch.choose,Meter.localOp,Meter.both]

def guardM (e : Expr α) (yes no : Unit → Meter (Branch α β)) : Meter (Branch α β) :=
  (valueM e).next fun v => match v with
    | none => (yes ()).both (no ()) (.fork (.eq e 0))
    | some q => if q = 0 then yes () else no ()

@[simp] theorem guardM_out (e : Expr α) (yes no : Unit → Meter (Branch α β)) :
    (guardM e yes no).out = Branch.guardZero e (fun u => (yes u).out) (fun u => (no u).out) := by
  simp only [guardM,Meter.next,valueM_out,Branch.guardZero]
  cases e.value? with
  | none => rfl
  | some q => by_cases h : q = 0 <;> simp [h]

def staticM (e : Expr α) : Meter (Branch α ℤ) :=
  (valueM e).localOp fun v => match v with
    | none => Branch.signOf e
    | some q => .leaf (if q < 0 then -1 else if 0 < q then 1 else 0)

@[simp] theorem staticM_out (e : Expr α) : (staticM e).out = Branch.staticSign e := by
  simp [staticM,Meter.localOp,Branch.staticSign]
  cases e.value? <;> rfl

/-- Number of leaves and forks visited by a full tree traversal. -/
def nodes : Branch α β → ℕ
  | .leaf _ => 1
  | .fork _ u v => nodes u + nodes v + 1

def leaves : Branch α β → ℕ
  | .leaf _ => 1
  | .fork _ u v => leaves u + leaves v

theorem bindM_steps (t : Branch α β) (f : β → Meter (Branch α γ)) (k : ℕ)
    (h : ∀ x, (f x).steps = k) :
    (bindM t f).steps = nodes t + leaves t * k := by
  induction t with
  | leaf => simp [bindM,Meter.localOp,nodes,leaves,h,add_comm]
  | fork _ _ _ a b => simp only [bindM,Meter.both,nodes,leaves,a,b,add_mul]; omega

theorem combineM_steps (f : β → γ → δ) (x : Branch α β) (y : Branch α γ) :
    (combineM f x y).steps = nodes x + leaves x * (nodes y + leaves y) := by
  unfold combineM
  apply bindM_steps
  intro a
  rw [bindM_steps _ _ 1 (fun _ => rfl),mul_one]

theorem leaves_combine (f : β → γ → δ) (x : Branch α β) (y : Branch α γ) :
    leaves (Branch.combine f x y) = leaves x * leaves y := by
  induction x with
  | leaf x =>
    simp only [Branch.combine,Branch.bind,leaves,one_mul]
    induction y <;> simp_all [Branch.bind,leaves]
  | fork _ _ _ a b => simp_all [Branch.combine,Branch.bind,leaves,add_mul]

assert_kernel_only guardM_out
assert_kernel_only combineM_steps
assert_kernel_only leaves_combine
end TetraStereo.Combinatorics.Universal.Work
