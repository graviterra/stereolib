import TetraStereo.Combinatorics.UniversalChoiceRate
import TetraStereo.Combinatorics.UniversalCellAlgebraicMeter
import TetraStereo.Combinatorics.UniversalEnergyScaleMeterBasic

/-!
# Arithmetic RAM cost of the optimal local error constant

Each measured expression is renamed in a single fold. The tolerance,
radius and placement quantifiers are charged on their respective input
formulas. The final tag and root index share the same boundary formula.
The eager cost includes encoding even when the tag is unreachable, in
which case the root field has no interpretation.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Rate
open Cell Energy.Scale HexagonCage.Runtime Work

variable {α : Type}

section Request
variable (f : Formula α) (es : List (Expr α)) (y : Expr α)

def requestM : Meter (Formula (α ⊕ Params)) :=
  let eps := Expr.var (Sum.inr noise)
  let tests := Work.foldM .top Formula.and (fun e =>
    (renameEM Sum.inl e).localOp (fun v => within v eps)) es
  let goal := (renameEM Sum.inl y).localOp (fun v => within v (.var (Sum.inr factor) * eps))
  ((renameFM Sum.inl f).both tests Formula.and).both goal Formula.imp

def requestCost :=
  formulaNodes f + cells es (fun e => exprNodes e + 1) + 1 + (exprNodes y + 1) + 1

@[simp] theorem requestM_out : (requestM f es y).out = request f es y := by
  simp only [requestM,Meter.localOp,Meter.both,renameFM_out,foldM_out,renameEM_out,
    request,Formula.all]

theorem requestM_steps : (requestM f es y).steps = requestCost f es y := by
  simp only [requestM,Meter.localOp,Meter.both,renameFM_steps,foldM_steps,
    renameEM_steps,requestCost]
end Request

section Parameters
variable (g : Formula Params)

def admitM : Meter (Formula Unit) :=
  let allSmall := (unitOp (atScale g)).next (everyFM [()] (.inl ()))
  let test := allSmall.localOp (Formula.and (.lt 0 (.var (.inl ()))))
  (test.next (someFM [()] ())).localOp (Formula.and (.le 0 (.var ())))

def admitCost :=
  let allSmall := everyF [()] (.inl ()) (atScale g)
  let test := Formula.and (.lt 0 (.var (.inl ()))) allSmall
  1 + everyCost [()] (atScale g) + 1 + 1 + someCost [()] test + 1 + 1

@[simp] theorem admitM_out : (admitM g).out = admit g := by
  simp only [admitM,Meter.localOp,Meter.next,unitOp,everyFM_out,someFM_out,admit]

theorem admitM_steps : (admitM g).steps = admitCost g := by
  simp only [admitM,Meter.localOp,Meter.next,unitOp,everyFM_out,everyFM_steps,
    someFM_steps,admitCost]
end Parameters

variable [DecidableEq α] (xs : List α) (f : Formula α) (es : List (Expr α)) (y : Expr α)

def ratesM := ((requestM f es y).next (everyFM xs noise)).next admitM

def ratesCost :=
  let g := request f es y
  requestCost f es y + everyCost xs g + 1 + admitCost (everyF xs noise g) + 1

@[simp] theorem ratesM_out : (ratesM xs f es y).out = rates xs f es y := by
  simp only [ratesM,Meter.next,requestM_out,everyFM_out,admitM_out,rates]

theorem ratesM_steps : (ratesM xs f es y).steps = ratesCost xs f es y := by
  simp only [ratesM,Meter.next,requestM_out,requestM_steps,everyFM_out,everyFM_steps,
    admitM_steps,ratesCost]

def optimumM :=
  (ratesM xs f es y).next fun g =>
    ((reportM g).both (cutCoeffsM g) Prod.mk).next fun z =>
      (encodeRootM z.1.2 z.2).localOp (Prod.mk z.1.1)

def optimumCost :=
  let g := rates xs f es y
  let code := encodeRootCost (boundary g) (cutCoeffs g)
  ratesCost xs f es y + (reportCost g + cutCoeffsCost g + 1 + (code + 1) + 1) + 1

@[simp] theorem optimumM_out : (optimumM xs f es y).out = optimum xs f es y := by
  simp only [optimumM,Meter.next,Meter.both,Meter.localOp,ratesM_out,reportM_out,
    cutCoeffsM_out,encodeRootM_out,optimum,rootCode]

theorem optimumM_steps : (optimumM xs f es y).steps = optimumCost xs f es y := by
  simp only [optimumM,Meter.next,Meter.both,Meter.localOp,ratesM_out,ratesM_steps,
    reportM_out,reportM_steps,cutCoeffsM_out,cutCoeffsM_steps,encodeRootM_steps,optimumCost]

theorem optimumM_spec (full : ∀ i, i ∈ xs) :
    let m := optimumM xs f es y
    Answer {K | Works f es y K} m.out.1 m.out.2 ∧ m.steps = optimumCost xs f es y := by
  simp only [optimumM_out,optimumM_steps,and_true]
  exact @optimum_spec α _ xs full f es y

assert_kernel_only requestM_out
assert_kernel_only requestM_steps
assert_kernel_only admitM_out
assert_kernel_only admitM_steps
assert_kernel_only ratesM_out
assert_kernel_only ratesM_steps
assert_kernel_only optimumM_out
assert_kernel_only optimumM_steps
assert_kernel_only optimumM_spec

end TetraStereo.Combinatorics.Universal.Choice.Rate
