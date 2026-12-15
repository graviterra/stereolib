import TetraStereo.Combinatorics.UniversalPotentialMeterRename

/-!
# Arithmetic RAM work for potential compilation

The implementation returns the next unused label alongside each graph.
In a binary node that label from the left child starts the right child,
so no subtree is rescanned to count its gates. Finite renaming reuses
the final label as a bound. Exponents pay one multiplication per unit.
-/
namespace TetraStereo.Combinatorics.Universal.Potential
open HexagonCage.Runtime Work
variable {α : Type}

def powerM (x : Expr α) : ℕ → Meter (Expr α)
  | 0 => unitOp 1
  | n+1 => (powerM x n).localOp (· * x)

@[simp] theorem powerM_out (x : Expr α) (n : ℕ) : (powerM x n).out = power x n := by
  induction n <;> simp_all only [powerM,power,unitOp,Meter.localOp]

theorem powerM_steps (x : Expr α) (n : ℕ) : (powerM x n).steps = n+1 := by
  induction n <;> simp_all only [powerM,unitOp,Meter.localOp]

def Unary.gateM (op : Unary) (z x : Expr α) : Meter (Formula α) :=
  match op with
  | .sqrt => unitOp (op.gate z x)
  | .pow n => (powerM x n).localOp (Formula.eq z)

def Unary.cost : Unary → ℕ
  | .sqrt => 1
  | .pow n => n + 2

@[simp] theorem Unary.gateM_out (op : Unary) (z x : Expr α) :
    (op.gateM z x).out = op.gate z x := by
  cases op <;> simp only [gateM,gate,unitOp,Meter.localOp,powerM_out]

theorem Unary.gateM_steps (op : Unary) (z x : Expr α) :
    (op.gateM z x).steps = op.cost := by
  cases op <;> simp only [gateM,cost,unitOp,Meter.localOp,powerM_steps]

def buildM : Potential α → ℕ → Meter (ℕ × Formula (α ⊕ ℕ))
  | .poly e, k => (renameEM Sum.inl e).localOp fun v => (k+1,.eq (wire k) v)
  | .unary op a, k =>
    (a.buildM (k+1)).both (op.gateM (wire k) (wire (k+1))) fun t g =>
      (t.1,.and t.2 g)
  | .bin op a b, k =>
    (a.buildM (k+1)).next fun l => (b.buildM l.1).localOp fun r =>
      (r.1,.and l.2 (.and r.2 (op.gate (wire k) (wire (k+1)) (wire l.1))))

def buildCost : Potential α → ℕ
  | .poly e => exprNodes e + 1
  | .unary op a => a.buildCost + op.cost + 1
  | .bin _ a b => a.buildCost + (b.buildCost + 1) + 1

@[simp] theorem buildM_out (p : Potential α) (k : ℕ) :
    (p.buildM k).out = (k+p.size,p.graphAt k) := by
  induction p generalizing k with
  | poly e => simp only [buildM,graphAt,size,Meter.localOp,renameEM_out]
  | unary op a ih =>
    simp only [buildM,graphAt,size,Meter.both,Unary.gateM_out,ih]
    rw [show k+1+a.size = k+(a.size+1) by omega]
  | bin op a b l r =>
    simp only [buildM,graphAt,size,Meter.localOp,Meter.next,l,r]
    rw [show k+1+a.size+b.size = k+(a.size+b.size+1) by omega]

theorem buildM_steps (p : Potential α) (k : ℕ) : (p.buildM k).steps = p.buildCost := by
  induction p generalizing k <;> simp_all only [buildM,buildCost,Meter.localOp,Meter.next,
    Meter.both,renameEM_steps,Unary.gateM_steps]

def graphM (p : Potential α) := (p.buildM 0).localOp Prod.snd

@[simp] theorem graphM_out (p : Potential α) : p.graphM.out = p.graph := by
  simp only [graphM,Meter.localOp,buildM_out,graph]

theorem graphM_steps (p : Potential α) : p.graphM.steps = p.buildCost + 1 := by
  simp only [graphM,Meter.localOp,buildM_steps]

def outputM (_p : Potential α) : Meter (Expr (α ⊕ ℕ)) := unitOp (wire 0)

@[simp] theorem outputM_out (p : Potential α) : p.outputM.out = p.output := rfl
theorem outputM_steps (p : Potential α) : p.outputM.steps = 1 := rfl

/-- The size argument used in the test is the counter already returned
by buildM. The proof tying it to p.size is erased. -/
def compactAt (p : Potential α) (n : ℕ) (e : n = p.size) : α ⊕ ℕ → α ⊕ p.Aux :=
  Sum.map id fun j => if h : j < n then ⟨j,e ▸ h⟩ else ⟨0,p.size_pos⟩

theorem compactAt_eq (p : Potential α) (n : ℕ) (e : n = p.size) :
    p.compactAt n e = p.compact := by subst n; rfl

theorem counter (p : Potential α) : (p.buildM 0).out.1 = p.size := by simp

def finiteGraphM (p : Potential α) : Meter (Formula (α ⊕ p.Aux)) :=
  let b := p.buildM 0
  let f := renameFM (p.compactAt b.out.1 p.counter) b.out.2
  ⟨f.out,b.steps + f.steps + 1⟩

@[simp] theorem finiteGraphM_out (p : Potential α) : p.finiteGraphM.out = p.finiteGraph := by
  simp only [finiteGraphM,renameFM_out,compactAt_eq,buildM_out,finiteGraph,graph]

theorem finiteGraphM_steps (p : Potential α) :
    p.finiteGraphM.steps = p.buildCost + formulaNodes p.graph + 1 := by
  simp only [finiteGraphM,renameFM_steps,buildM_out,buildM_steps,graph]

def finiteOutputM (p : Potential α) : Meter (Expr (α ⊕ p.Aux)) :=
  unitOp (.var (.inr ⟨0,p.size_pos⟩))

@[simp] theorem finiteOutputM_out (p : Potential α) :
    p.finiteOutputM.out = p.finiteOutput := by
  change Expr.var (Sum.inr (⟨0,p.size_pos⟩ : p.Aux)) = Expr.var (Sum.inr (p.index 0))
  rw [index,dif_pos p.size_pos]

theorem finiteOutputM_steps (p : Potential α) : p.finiteOutputM.steps = 1 := rfl

assert_kernel_only powerM_out
assert_kernel_only powerM_steps
assert_kernel_only buildM_out
assert_kernel_only buildM_steps
assert_kernel_only graphM_out
assert_kernel_only graphM_steps
assert_kernel_only outputM_out
assert_kernel_only outputM_steps
assert_kernel_only finiteGraphM_out
assert_kernel_only finiteGraphM_steps
assert_kernel_only finiteOutputM_out
assert_kernel_only finiteOutputM_steps

end TetraStereo.Combinatorics.Universal.Potential
