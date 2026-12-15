import TetraStereo.Combinatorics.UniversalPotentialMeter

/-!
# A linear bound for the compiler including finite renaming

The input measure counts one per operator, all nodes of polynomial
leaves and the numerical values of exponents. Thus the estimate is
linear when exponents are counted in unary. It concerns writing the
energy graph and its names, independently of quantifier elimination.
-/
namespace TetraStereo.Combinatorics.Universal.Potential
open HexagonCage.Runtime Work
variable {α : Type}

def inputSize : Potential α → ℕ
  | .poly e => exprNodes e + 1
  | .unary .sqrt a => a.inputSize + 1
  | .unary (.pow n) a => a.inputSize + n + 1
  | .bin _ a b => a.inputSize + b.inputSize + 1

theorem size_le (p : Potential α) : p.size ≤ p.inputSize := by
  induction p with
  | poly e => simp [size,inputSize]
  | unary op a ih => cases op <;> simp only [size,inputSize] <;> omega
  | bin op a b l r => simp only [size,inputSize]; omega

theorem power_nodes (j n : ℕ) :
    exprNodes (power (wire (α := α) j) n) = 2*n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change exprNodes (power (wire (α := α) j) n) + 1 + 1 = _
    omega

theorem build_bound (p : Potential α) (k : ℕ) :
    p.buildCost + formulaNodes (p.graphAt k) ≤ 16 * p.inputSize := by
  induction p generalizing k with
  | poly e =>
    simp only [buildCost,graphAt,formulaNodes,exprNodes_rename,wire,exprNodes,inputSize]
    omega
  | unary op a ih =>
    have h := ih (k+1)
    cases op with
    | sqrt =>
      change a.buildCost + 1 + 1 + (formulaNodes (a.graphAt (k+1)) + 13 + 1) ≤
        16 * (a.inputSize + 1)
      omega
    | pow n =>
      change a.buildCost + (n+2) + 1 + (formulaNodes (a.graphAt (k+1)) +
        (1 + exprNodes (power (wire (α := α) (k+1)) n) + 1) + 1) ≤ 16 * (a.inputSize+n+1)
      rw [power_nodes]
      omega
  | bin op a b l r =>
    have hl := l (k+1)
    have hr := r (k+1+a.size)
    have h : formulaNodes (op.gate (wire (α := α) k) (wire (k+1)) (wire (k+1+a.size))) ≤ 10 := by
      cases op
      · exact (show 5 ≤ 10 by decide)
      · exact (show 5 ≤ 10 by decide)
      · exact (show 5 ≤ 10 by decide)
      · exact le_rfl
    simp only [buildCost,graphAt,formulaNodes,inputSize]
    omega

theorem finiteGraphM_bound (p : Potential α) :
    p.finiteGraphM.steps ≤ 16 * p.inputSize + 1 := by
  rw [finiteGraphM_steps]
  exact Nat.succ_le_succ (p.build_bound 0)

def sizeM : Potential α → Meter ℕ
  | .poly _ => unitOp 1
  | .unary _ a => a.sizeM.localOp Nat.succ
  | .bin _ a b => a.sizeM.both b.sizeM fun l r => l+r+1

@[simp] theorem sizeM_out (p : Potential α) : p.sizeM.out = p.size := by
  induction p <;> simp_all only [sizeM,size,unitOp,Meter.localOp,Meter.both]

theorem sizeM_steps (p : Potential α) : p.sizeM.steps = p.size := by
  induction p <;> simp_all only [sizeM,size,unitOp,Meter.localOp,Meter.both]

def rangeM (k : ℕ) : ℕ → Meter (List ℕ)
  | 0 => unitOp []
  | n+1 => (rangeM (k+1) n).localOp (k::·)

@[simp] theorem rangeM_out (k n : ℕ) : (rangeM k n).out = List.range' k n := by
  induction n generalizing k <;> simp_all only [rangeM,unitOp,Meter.localOp,List.range']

theorem rangeM_steps (k n : ℕ) : (rangeM k n).steps = n + 1 := by
  induction n generalizing k <;> simp_all only [rangeM,unitOp,Meter.localOp]

def auxM (p : Potential α) : Meter (List ℕ) := p.sizeM.next (rangeM 0)

@[simp] theorem auxM_out (p : Potential α) : p.auxM.out = p.aux := by
  simp only [auxM,Meter.next,sizeM_out,rangeM_out,aux,List.range_eq_range']

theorem auxM_steps (p : Potential α) : p.auxM.steps = 2*p.size + 2 := by
  simp only [auxM,Meter.next,sizeM_out,sizeM_steps,rangeM_steps]
  omega

/-- Preserve the length counter while generating the list. This avoids
computing the tree size at each index. -/
def finiteAuxM (p : Potential α) : Meter (List p.Aux) :=
  let n := p.sizeM
  let xs := rangeM 0 n.out
  let ys := emit xs.out fun i => unitOp (if h : i < n.out then
    (⟨i,(p.sizeM_out ▸ h)⟩ : p.Aux) else ⟨0,p.size_pos⟩)
  ⟨ys.out,n.steps + (xs.steps + ys.steps + 1) + 1⟩

@[simp] theorem finiteAuxM_out (p : Potential α) :
    p.finiteAuxM.out = List.finRange p.size := by
  simp only [finiteAuxM,emit,unitOp,rangeM_out,sizeM_out,← List.range_eq_range']
  change (List.range p.size).map p.index = List.finRange p.size
  rw [← List.map_coe_finRange_eq_range,List.map_map]
  simp [Function.comp_def]

theorem finiteAuxM_steps (p : Potential α) : p.finiteAuxM.steps = 4*p.size + 4 := by
  simp only [finiteAuxM,emit,unitOp,cells_const,rangeM_out,rangeM_steps,sizeM_out,
    sizeM_steps,List.length_range',loop]
  omega

theorem compiler_bound (p : Potential α) :
    p.finiteGraphM.steps + p.finiteOutputM.steps + p.finiteAuxM.steps ≤ 20*p.inputSize + 6 := by
  rw [finiteOutputM_steps,finiteAuxM_steps]
  have := p.finiteGraphM_bound
  have := p.size_le
  omega

assert_kernel_only finiteGraphM_bound
assert_kernel_only auxM_out
assert_kernel_only auxM_steps
assert_kernel_only finiteAuxM_out
assert_kernel_only finiteAuxM_steps
assert_kernel_only compiler_bound
end TetraStereo.Combinatorics.Universal.Potential
