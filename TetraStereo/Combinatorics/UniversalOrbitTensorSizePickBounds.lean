import TetraStereo.Combinatorics.UniversalOrbitTensorPickFormula
import TetraStereo.Combinatorics.UniversalEnergyScaleMeterBasic
import TetraStereo.Combinatorics.UniversalMeterJoinSyntax

/-!
# Arithmetic work of intrinsic lower and upper bounds

Each bounded quantifier has a single fresh scalar variable. Renaming
under a binder traverses every occurrence of the original expression
or formula. Bound comparisons invoke the full quantified predicate,
including at the nested name levels used to define extrema.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Binder

open HexagonCage.Runtime Work Energy.Scale

variable {α : Type}

def nextEM (e : Expr α) : Meter (Expr (Name α)) := renameEM Sum.inr e

def liftFM (f : Formula (Name α)) : Meter (Formula (Name (Name α))) :=
  renameFM (Sum.map id Sum.inr) f

def reflectFM (f : Formula (Name α)) :=
  substFM (fun i => unitOp (Sum.elim (fun _ => -here) (fun j => Expr.var (.inr j)) i)) f

@[simp] theorem nextEM_out (e : Expr α) : (nextEM e).out = nextE e := renameEM_out _ _

theorem nextEM_steps (e : Expr α) : (nextEM e).steps = exprNodes e := renameEM_steps _ _

@[simp] theorem liftFM_out (f : Formula (Name α)) : (liftFM f).out = liftF f := renameFM_out _ _

theorem liftFM_steps (f : Formula (Name α)) : (liftFM f).steps = formulaNodes f := renameFM_steps _ _

@[simp] theorem reflectFM_out (f : Formula (Name α)) : (reflectFM f).out = reflectF f := by
  simp only [reflectFM,substFM_out,unitOp,reflectF]

theorem reflectFM_steps (f : Formula (Name α)) : (reflectFM f).steps = formulaNodes f := by
  rw [reflectFM,substFM_steps (fee := 0) (fun _ => rfl),Nat.mul_zero,Nat.add_zero]

variable [DecidableEq α] (i : α) (f : Formula (Name α)) (e : Expr α)

def lowerFM :=
  ((nextEM e).localOp (fun a => f.imp (.le a here))).next (everyFM [()] i)

def lowerCost :=
  exprNodes e + 1 + everyCost [()] (f.imp (.le (nextE e) here)) + 1

@[simp] theorem lowerFM_out : (lowerFM i f e).out = lowerF i f e := by
  simp only [lowerFM,Meter.localOp,Meter.next,nextEM_out,everyFM_out,lowerF,allR]

theorem lowerFM_steps : (lowerFM i f e).steps = lowerCost f e := by
  simp only [lowerFM,Meter.localOp,Meter.next,nextEM_out,nextEM_steps,everyFM_steps,lowerCost]

def upperFM :=
  ((nextEM e).localOp (fun a => f.imp (.le here a))).next (everyFM [()] i)

def upperCost :=
  exprNodes e + 1 + everyCost [()] (f.imp (.le here (nextE e))) + 1

@[simp] theorem upperFM_out : (upperFM i f e).out = upperF i f e := by
  simp only [upperFM,Meter.localOp,Meter.next,nextEM_out,everyFM_out,upperF,allR]

theorem upperFM_steps : (upperFM i f e).steps = upperCost f e := by
  simp only [upperFM,Meter.localOp,Meter.next,nextEM_out,nextEM_steps,everyFM_steps,upperCost]

def glbFM :=
  let test := ((liftFM f).next fun g => lowerFM tip g here).both
    (nextEM e) fun h a => h.imp (.le here a)
  (lowerFM i f e).both (test.next (everyFM [()] i)) Formula.and

def glbCost :=
  lowerCost f e +
    (formulaNodes f + lowerCost (liftF f) here + 1 + exprNodes e + 1 +
      everyCost [()] ((lowerF tip (liftF f) here).imp (.le here (nextE e))) + 1) + 1

@[simp] theorem glbFM_out : (glbFM i f e).out = glbF i f e := by
  simp only [glbFM,Meter.both,Meter.next,liftFM_out,nextEM_out,lowerFM_out,everyFM_out,glbF,allR]

theorem glbFM_steps : (glbFM i f e).steps = glbCost f e := by
  simp only [glbFM,Meter.both,Meter.next,liftFM_out,liftFM_steps,nextEM_out,nextEM_steps,
    lowerFM_out,lowerFM_steps,everyFM_steps,glbCost]

def lubFM :=
  let test := ((liftFM f).next fun g => upperFM tip g here).both
    (nextEM e) fun h a => h.imp (.le a here)
  (upperFM i f e).both (test.next (everyFM [()] i)) Formula.and

def lubCost :=
  upperCost f e +
    (formulaNodes f + upperCost (liftF f) here + 1 + exprNodes e + 1 +
      everyCost [()] ((upperF tip (liftF f) here).imp (.le (nextE e) here)) + 1) + 1

@[simp] theorem lubFM_out : (lubFM i f e).out = lubF i f e := by
  simp only [lubFM,Meter.both,Meter.next,liftFM_out,nextEM_out,upperFM_out,everyFM_out,lubF,allR]

theorem lubFM_steps : (lubFM i f e).steps = lubCost f e := by
  simp only [lubFM,Meter.both,Meter.next,liftFM_out,liftFM_steps,nextEM_out,nextEM_steps,
    upperFM_out,upperFM_steps,everyFM_steps,lubCost]

assert_kernel_only nextEM_out
assert_kernel_only nextEM_steps
assert_kernel_only liftFM_out
assert_kernel_only liftFM_steps
assert_kernel_only reflectFM_out
assert_kernel_only reflectFM_steps
assert_kernel_only lowerFM_out
assert_kernel_only lowerFM_steps
assert_kernel_only upperFM_out
assert_kernel_only upperFM_steps
assert_kernel_only glbFM_out
assert_kernel_only glbFM_steps
assert_kernel_only lubFM_out
assert_kernel_only lubFM_steps

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Binder
