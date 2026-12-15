import TetraStereo.Combinatorics.UniversalCellAlgebraicMeter

/-!
# Work to read an exact root code back into a scalar predicate

Construct the coefficient zero test and the rank guards eagerly.
A repeated real root has just one rank.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open Work HexagonCage.Runtime

def equalsM (k : ℤ) (t : Branch Unit ℤ) : Meter (Formula Unit) :=
  chooseM (fun s => unitOp (if s = k then .top else .bot)) t

theorem equalsM_steps (k : ℤ) (t : Branch Unit ℤ) :
    (equalsM k t).steps = nodes t + leaves t := by
  unfold equalsM
  induction t with
  | leaf => rfl
  | fork _ _ _ l r => simp only [chooseM,Meter.both,nodes,leaves,l,r]; omega

def codeExprM : List ℚ → Meter (Expr Unit)
  | [] => unitOp 0
  | q::qs => (codeExprM qs).localOp (fun e => .rat q + .var () * e)

@[simp] theorem codeExprM_out (q : List ℚ) : (codeExprM q).out = codeExpr q := by
  induction q <;> simp_all only [codeExpr,codeExprM,Meter.localOp,unitOp]

theorem codeExprM_steps (q : List ℚ) : (codeExprM q).steps = q.length + 1 := by
  induction q <;> simp_all only [codeExprM,Meter.localOp,unitOp,List.length_nil,List.length_cons]

def decodeRootM (c : RootCode) : Meter (Formula Unit) :=
  let coeff := emit c.1 fun q => unitOp (Expr.rat q : Expr Unit)
  let zeroCheck := (coeff.next (fun u => endM u true)).next (equalsM 0)
  let rank := (rankQueryM c.1).next (equalsM (4 * (c.2:ℤ)))
  zeroCheck.both ((codeExprM c.1).both rank (fun e g => (Formula.eq e 0).and g))
    fun z h => z.not.and h

def decodeCost (c : RootCode) :=
  let u : UP Unit := c.1.map Expr.rat
  let t := UP.endSign u true
  let r := rankQuery c.1
  let zeroCheck := loop c.1.length 1 + (endM u true).steps + 1 + (nodes t + leaves t) + 1
  let rank := rankQueryCost c.1 + (nodes r + leaves r) + 1
  zeroCheck + (c.1.length + 1 + rank + 1) + 1

@[simp] theorem decodeRootM_out (c : RootCode) : (decodeRootM c).out = decodeRoot c := by
  simp only [decodeRootM,emit,unitOp,Meter.next,Meter.both,equalsM,chooseM_out,rankQueryM_out,
    codeExprM_out,endM_out,decodeRoot,UP.zeroTest]

theorem decodeRootM_spec (c : RootCode) :
    (∀ a, a ∈ ray (decodeRootM c).out ↔ Represents c a) ∧
      (decodeRootM c).steps = decodeCost c := by
  refine ⟨fun a => by rw [decodeRootM_out,decodeRoot_iff],?_⟩
  simp only [decodeRootM,emit,unitOp,Meter.next,Meter.both,equalsM_steps,rankQueryM_out,
    rankQueryM_steps,codeExprM_steps,endM_out,cells_const,decodeCost]

assert_kernel_only decodeRootM_out
assert_kernel_only decodeRootM_spec
end TetraStereo.Combinatorics.Universal.Cell
