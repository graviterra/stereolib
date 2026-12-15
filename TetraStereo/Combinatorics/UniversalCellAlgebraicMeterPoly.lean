import TetraStereo.Combinatorics.UniversalCellAlgebraicPoly
import TetraStereo.Combinatorics.UniversalMeterDecide

/-!
# Arithmetic RAM work to compute the rational cut coefficients

Expansion, zero tests, multiplication, and rational evaluation all use
the existing metered polynomial primitives. Even a comparison that
vanishes identically pays for its expansion and its full zero test.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open HexagonCage.Runtime Work

private def isZeroM (t : Branch Unit ℤ) : Meter (Formula Unit) :=
  chooseM (fun s => unitOp (if s = 0 then .top else .bot)) t

private theorem isZeroM_steps (t : Branch Unit ℤ) :
    (isZeroM t).steps = nodes t + leaves t := by
  unfold isZeroM
  induction t with
  | leaf => rfl
  | fork _ _ _ l r => simp only [chooseM,Meter.both,nodes,leaves,l,r]; omega

private def cleanM (p : UP Unit) : Meter (UP Unit) :=
  ((endM p true).next isZeroM).next fun g =>
    (checkM (fun _ => 0) g).localOp fun yes => if yes then [1] else p

private def cleanCost (p : UP Unit) : ℕ :=
  let t := UP.endSign p true
  (endM p true).steps + (nodes t + leaves t) + 1 + (formulaNodes (UP.zeroTest p) + 1) + 1

private theorem cleanM_out (p : UP Unit) :
    (cleanM p).out = if (UP.zeroTest p).check (fun _ => 0) then [1] else p := by
  simp only [cleanM,isZeroM,Meter.next,Meter.localOp,endM_out,chooseM_out,unitOp,
    checkM_out,UP.zeroTest]

private theorem cleanM_steps (p : UP Unit) : (cleanM p).steps = cleanCost p := by
  simp only [cleanM,Meter.next,Meter.localOp,endM_out,isZeroM_steps,checkM_steps,cleanCost]
  simp only [isZeroM,chooseM_out,unitOp,UP.zeroTest]

def cutProductM : Formula Unit → Meter (UP Unit)
  | .top | .bot => unitOp [1]
  | .lt a b | .le a b | .eq a b => (expandM () (.sub a b)).next cleanM
  | .and f g | .or f g =>
    ((cutProductM f).both (cutProductM g) Prod.mk).next fun z => timesM z.1 z.2
  | .not f => (cutProductM f).localOp id

def cutProductCost : Formula Unit → ℕ
  | .top | .bot => 1
  | .lt a b | .le a b | .eq a b =>
    (expandM () (.sub a b)).steps + cleanCost (expand () (.sub a b)) + 1
  | .and f g | .or f g =>
    cutProductCost f + cutProductCost g + 1 + (timesM (cutProduct f) (cutProduct g)).steps + 1
  | .not f => cutProductCost f + 1

@[simp] theorem cutProductM_out (f : Formula Unit) : (cutProductM f).out = cutProduct f := by
  induction f <;> simp_all only [cutProductM,Meter.next,unitOp,Meter.localOp,Meter.both,
    expandM_out,cleanM_out,timesM_out,cutProduct,id] <;> rfl

theorem cutProductM_steps (f : Formula Unit) : (cutProductM f).steps = cutProductCost f := by
  induction f <;> simp_all only [cutProductM,Meter.next,unitOp,Meter.localOp,Meter.both,
    expandM_out,cleanM_steps,cutProductCost,cutProductM_out]

def cutCoeffsM (f : Formula Unit) :=
  (cutProductM f).next fun p => emit p (evalQM (fun _ => 0))

def cutCoeffsCost (f : Formula Unit) := cutProductCost f + cells (cutProduct f) exprNodes + 1

@[simp] theorem cutCoeffsM_out (f : Formula Unit) : (cutCoeffsM f).out = cutCoeffs f := by
  simp only [cutCoeffsM,Meter.next,cutProductM_out,emit,evalQM_out,cutCoeffs]

theorem cutCoeffsM_steps (f : Formula Unit) : (cutCoeffsM f).steps = cutCoeffsCost f := by
  simp only [cutCoeffsM,Meter.next,cutProductM_steps,cutProductM_out,emit,evalQM_steps,
    cutCoeffsCost]

assert_kernel_only cutProductM_out
assert_kernel_only cutProductM_steps
assert_kernel_only cutCoeffsM_out
assert_kernel_only cutCoeffsM_steps

end TetraStereo.Combinatorics.Universal.Cell
