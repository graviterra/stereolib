import TetraStereo.Combinatorics.UniversalCellGraph
import TetraStereo.Combinatorics.UniversalEnergyScaleMeterBasic
import TetraStereo.Combinatorics.UniversalMeterJoinSyntax

/-!
# Compiling the symbolic adjacency matrix on the arithmetic RAM

Reading an endpoint coordinate returns a reference to its supplied
expression. Each occurrence pays the full traversal to rename that
expression. The second traversal to remove the spatial names is
charged on the expanded substitution. All three quantifier blocks
of a directed contact use the measured projection algorithm.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open HexagonCage.Runtime Work Energy.Scale Energy.ComponentCount

variable {α β σ : Type}

section Substitute

variable {a : α → Meter (Expr α)} {extra : α → ℕ} (h : ∀ i, (a i).steps = extra i + 1)
include h

private theorem substEM_extra (e : Expr α) :
    (substEM a e).steps = exprNodes e + ((Join.varsE e).map extra).sum := by
  induction e <;> simp_all only [substEM,Join.varsE,exprNodes,unitOp,Meter.both,
    List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;>
    omega

private theorem substFM_extra (f : Formula α) :
    (substFM a f).steps = formulaNodes f + ((Join.vars f).map extra).sum := by
  induction f <;> simp_all only [substFM,Join.vars,formulaNodes,unitOp,Meter.both,
    Meter.localOp,substEM_extra h,List.map_append,List.sum_append,List.map_nil,
    List.sum_nil] <;> omega

end Substitute

section Endpoint

variable (x : α → Expr β) (r : β) (c : Formula (α ⊕ β))

def loadM : α ⊕ β → Meter (Expr (α ⊕ β))
  | .inl i => (unitOp (x i)).next (renameEM Sum.inr)
  | .inr j => unitOp (.var (.inr j))

def loadExtra : α ⊕ β → ℕ
  | .inl i => exprNodes (x i) + 1
  | .inr _ => 0

theorem loadM_out :
    (fun i => (loadM x i).out) =
      Sum.elim (fun i => (x i).rename Sum.inr) (Expr.var ∘ Sum.inr) := by
  funext i
  cases i <;> simp only [loadM,Meter.next,unitOp,renameEM_out,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply]

theorem loadM_steps (i : α ⊕ β) : (loadM x i).steps = loadExtra x i + 1 := by
  cases i <;> simp only [loadM,loadExtra,Meter.next,unitOp,renameEM_steps]
  omega

def endpointFM := (substFM (loadM x) c).next (renameFM (Sum.elim (fun _ => r) id))

def endpointCost :=
  let expanded := Join.substF
    (Sum.elim (fun i => (x i).rename Sum.inr) (Expr.var ∘ Sum.inr)) c
  formulaNodes c + ((Join.vars c).map (loadExtra x)).sum + formulaNodes expanded + 1

@[simp] theorem endpointFM_out : (endpointFM x r c).out = endpointF x r c := by
  simp only [endpointFM,Meter.next,substFM_out,loadM_out,renameFM_out,endpointF]

theorem endpointFM_steps : (endpointFM x r c).steps = endpointCost x c := by
  simp only [endpointFM,Meter.next,substFM_out,loadM_out,substFM_extra (loadM_steps x),
    renameFM_steps,endpointCost]

end Endpoint

variable [DecidableEq α] (xs : List α)

section Near

variable [DecidableEq σ] (c : Formula (α ⊕ β)) (u : α → σ) (p : β → σ) (t : σ)

def closePointFM :=
  ((renameFM (Sum.elim Sum.inl (Sum.inr ∘ p)) c).both
    (ltFM xs (Sum.inr ∘ u) Sum.inl (.var (.inr t))) Formula.and).next (someFM xs t)

def closePointCost :=
  let body := (fibreF c p).and (ltF xs (Sum.inr ∘ u) Sum.inl (.var (.inr t)))
  formulaNodes c + loop xs.length 1 + 1 + someCost xs body + 1

@[simp] theorem closePointFM_out :
    (closePointFM xs c u p t).out = closePointF xs c u p t := by
  simp only [closePointFM,Meter.next,Meter.both,renameFM_out,ltFM_out,someFM_out,
    closePointF,fibreF]

theorem closePointFM_steps :
    (closePointFM xs c u p t).steps = closePointCost xs c u p t := by
  simp only [closePointFM,Meter.next,Meter.both,renameFM_out,ltFM_out,someFM_steps,
    renameFM_steps,ltFM_steps,closePointCost,fibreF]

end Near

variable [DecidableEq β] (r : β) (c d : Formula (α ⊕ β))

def limitFM :=
  ((closePointFM xs c (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) (.inl ())).localOp
    (fun f => (Formula.lt 0 (.var (.inl ()))).imp f)).next (everyFM [()] (.inr r))

def limitCost :=
  let body : Formula (Unit ⊕ (α ⊕ β)) := (Formula.lt 0 (.var (.inl ()))).imp
    (closePointF xs c (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) (.inl ()))
  closePointCost xs c (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    (Sum.inl () : Unit ⊕ (α ⊕ β)) + 1 + everyCost [()] body + 1

@[simp] theorem limitFM_out : (limitFM xs r c).out = limitF xs r c := by
  simp only [limitFM,Meter.next,Meter.localOp,closePointFM_out,everyFM_out,limitF]

theorem limitFM_steps : (limitFM xs r c).steps = limitCost xs c := by
  simp only [limitFM,Meter.next,Meter.localOp,closePointFM_out,closePointFM_steps,
    everyFM_steps,limitCost]

def hitsFM := ((limitFM xs r d).localOp c.and).next (someFM xs r)

def hitsCost := limitCost xs d + 1 + someCost xs (c.and (limitF xs r d)) + 1

@[simp] theorem hitsFM_out : (hitsFM xs r c d).out = hitsF xs r c d := by
  simp only [hitsFM,Meter.next,Meter.localOp,limitFM_out,someFM_out,hitsF]

theorem hitsFM_steps : (hitsFM xs r c d).steps = hitsCost xs r c d := by
  simp only [hitsFM,Meter.next,Meter.localOp,limitFM_out,limitFM_steps,someFM_steps,hitsCost]

def edgeFM := (hitsFM xs r c d).both (hitsFM xs r d c) Formula.or

def edgeCost := hitsCost xs r c d + hitsCost xs r d c + 1

@[simp] theorem edgeFM_out : (edgeFM xs r c d).out = edgeF xs r c d := by
  simp only [edgeFM,Meter.both,hitsFM_out,edgeF]

theorem edgeFM_steps : (edgeFM xs r c d).steps = edgeCost xs r c d := by
  simp only [edgeFM,Meter.both,hitsFM_steps,edgeCost]

variable (cs : List (Formula (α ⊕ β)))

def matrixM := emit cs fun f => emit cs fun g => edgeFM xs r g f

def matrixCost := cells cs fun f => cells cs fun g => edgeCost xs r g f

@[simp] theorem matrixM_out :
    (matrixM xs r cs).out = cs.map fun f => cs.map fun g => edgeF xs r g f := by
  simp only [matrixM,emit,edgeFM_out]

theorem matrixM_steps : (matrixM xs r cs).steps = matrixCost xs r cs := by
  simp only [matrixM,emit,edgeFM_steps,matrixCost]

assert_kernel_only endpointFM_out
assert_kernel_only endpointFM_steps
assert_kernel_only limitFM_steps
assert_kernel_only hitsFM_steps
assert_kernel_only edgeFM_steps
assert_kernel_only matrixM_out
assert_kernel_only matrixM_steps

end TetraStereo.Combinatorics.Universal.Cell
