import TetraStereo.Combinatorics.UniversalOrbitTensorSizePickBounds

/-!
# Metered intrinsic choice on arbitrary real fibres

Projection, interval search and reflection are all syntax programs.
Every use of a projected predicate pays for the full elimination
stage. Fixed-size comparisons and Boolean combinations refer to
previously computed expressions. The filler name affects the output
syntax but contributes a constant lookup fee at each use.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut

open HexagonCage.Runtime Work Energy.Scale

variable {α : Type} [DecidableEq α]

namespace Binder

variable (i : α) (f : Formula (Name α)) (a e : Expr α)

def reachFM :=
  (nextEM a).next fun u =>
    let test := (nextEM u).both (liftFM f) fun v g =>
      (Formula.lt v here).imp ((Formula.lt here (nextE here)).imp g)
    (test.next (everyFM [()] tip)).localOp (Formula.and (.le here (u + 1)))

def reachCost :=
  let test := (Formula.lt (nextE (nextE a)) here).imp
    ((Formula.lt here (nextE here)).imp (liftF f))
  exprNodes a + (exprNodes (nextE a) + formulaNodes f + 1 + everyCost [()] test + 1 + 1) + 1

@[simp] theorem reachFM_out : (reachFM f a).out = reachF f a := by
  simp only [reachFM,Meter.next,Meter.both,Meter.localOp,nextEM_out,liftFM_out,
    everyFM_out,reachF,allR]

theorem reachFM_steps : (reachFM f a).steps = reachCost f a := by
  simp only [reachFM,Meter.next,Meter.both,Meter.localOp,nextEM_out,liftFM_out,
    nextEM_steps,liftFM_steps,everyFM_steps,reachCost]

def midpointFM :=
  let bound := ((reachFM f a).next liftFM).next fun g => lubFM tip g here
  let test := (nextEM a).both (nextEM e) fun u v =>
    (Formula.lt u here).and (.eq v (Expr.rat (1/2) * (u + here)))
  (bound.both test Formula.and).next (someFM [()] i)

def midpointCost :=
  let bound := reachCost f a + formulaNodes (reachF f a) + 1 + lubCost (liftF (reachF f a)) here + 1
  let body := (lubF tip (liftF (reachF f a)) here).and
    ((Formula.lt (nextE a) here).and (.eq (nextE e) (Expr.rat (1/2) * (nextE a + here))))
  bound + (exprNodes a + exprNodes e + 1) + 1 + someCost [()] body + 1

@[simp] theorem midpointFM_out : (midpointFM i f a e).out = midpointF i f a e := by
  simp only [midpointFM,Meter.next,Meter.both,reachFM_out,liftFM_out,lubFM_out,nextEM_out,
    someFM_out,midpointF,anyR]

theorem midpointFM_steps : (midpointFM i f a e).steps = midpointCost f a e := by
  simp only [midpointFM,Meter.next,Meter.both,reachFM_out,reachFM_steps,liftFM_out,liftFM_steps,
    lubFM_out,lubFM_steps,nextEM_out,nextEM_steps,someFM_steps,midpointCost]

def firstFM :=
  let bound := ((unitOp (halfF f)).next liftFM).next fun g => glbFM tip g here
  let test := (nextEM e).next fun u =>
    ((liftFM f).next fun g => midpointFM tip g here u).localOp fun mid =>
      (f.and (.eq u here)).or (f.not.and mid)
  (bound.both test Formula.and).next (someFM [()] i)

def firstCost :=
  let bound := 1 + formulaNodes (halfF f) + 1 + glbCost (liftF (halfF f)) here + 1
  let test := exprNodes e + (formulaNodes f + midpointCost (liftF f) here (nextE e) + 1 + 1) + 1
  let body := (glbF tip (liftF (halfF f)) here).and
    ((f.and (.eq (nextE e) here)).or (f.not.and (midpointF tip (liftF f) here (nextE e))))
  bound + test + 1 + someCost [()] body + 1

@[simp] theorem firstFM_out : (firstFM i f e).out = firstF i f e := by
  simp only [firstFM,Meter.next,Meter.both,Meter.localOp,unitOp,liftFM_out,glbFM_out,nextEM_out,
    midpointFM_out,someFM_out,firstF,anyR]

theorem firstFM_steps : (firstFM i f e).steps = firstCost f e := by
  simp only [firstFM,Meter.next,Meter.both,Meter.localOp,unitOp,liftFM_out,liftFM_steps,
    glbFM_out,glbFM_steps,nextEM_out,nextEM_steps,midpointFM_out,midpointFM_steps,someFM_steps,
    firstCost]

assert_kernel_only reachFM_out
assert_kernel_only reachFM_steps
assert_kernel_only midpointFM_out
assert_kernel_only midpointFM_steps
assert_kernel_only firstFM_out
assert_kernel_only firstFM_steps
end Binder

open Binder

variable (i : α) (f : Formula (Unit ⊕ α)) (e : Expr α)

def pickFM :=
  let nonneg := (unitOp (halfF f)).next (someFM [()] i)
  let opposite := ((reflectFM f).both (unitOp (-e)) Prod.mk).next fun p => firstFM i p.1 p.2
  (nonneg.both (firstFM i f e) Prod.mk).both opposite fun p q =>
    (p.1.and p.2).or (p.1.not.and q)

def pickCost (_i : α) (g : Formula (Unit ⊕ α)) (t : Expr α) :=
  1 + someCost [()] (halfF g) + 1 + firstCost g t + 1 +
    (formulaNodes g + 1 + 1 + firstCost (reflectF g) (-t) + 1) + 1

@[simp] theorem pickFM_out : (pickFM i f e).out = pickF i f e := by
  simp only [pickFM,Meter.next,Meter.both,unitOp,someFM_out,firstFM_out,reflectFM_out,pickF,anyR]

theorem pickFM_steps : (pickFM i f e).steps = pickCost i f e := by
  simp only [pickFM,Meter.next,Meter.both,unitOp,someFM_steps,firstFM_steps,
    reflectFM_out,reflectFM_steps,pickCost]

theorem pickFM_spec :
    (∀ x, (pickFM i f e).out.Holds x ↔
      Pick {t : ℝ | f.Holds (Sum.elim (fun _ => t) x)} (e.eval x)) ∧
    (pickFM i f e).steps = pickCost i f e :=
  ⟨by rw [pickFM_out]; exact pickF_iff i f e,pickFM_steps ..⟩

assert_kernel_only pickFM_out
assert_kernel_only pickFM_steps
assert_kernel_only pickFM_spec

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
