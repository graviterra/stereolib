import TetraStereo.Combinatorics.UniversalEnergyScaleSyntax
import TetraStereo.Combinatorics.UniversalPotentialMeterBound

/-!
# Work for quantifier blocks, distances and sublevel membership

Each block maps its bound labels, performs polynomial elimination in
the same order as Quantified.compile and traverses the entire result to
drop the bound name space. Each use of the membership predicate builds
its own graph and auxiliary list. The applications here use fixed-depth
injections and projections of sum types as local label operations.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.Scale
open HexagonCage.Runtime Work Quantified

variable {α σ τ : Type}

section Blocks
variable [DecidableEq σ] [DecidableEq τ] (ys : List τ) (r : σ) (f : Formula (τ ⊕ σ))

def someFM : Meter (Formula σ) :=
  ((emit ys (fun j => unitOp (Sum.inl j))).next (fun zs => projectM zs f)).next
    (renameFM (Sum.elim (fun _ => r) id))

def someCost :=
  let zs : List (τ ⊕ σ) := ys.map Sum.inl
  loop ys.length 1 + stages zs f + 1 + formulaNodes (Universal.project zs f) + 1

@[simp] theorem someFM_out : (someFM ys r f).out = someF ys r f := by
  simp only [someFM,Meter.next,emit,unitOp,projectM_out,renameFM_out,
    someF,compile_exList,Quantified.compile]

theorem someFM_steps : (someFM ys r f).steps = someCost ys f := by
  simp only [someFM,Meter.next,emit,unitOp,cells_const,projectM_steps,
    projectM_out,renameFM_steps,someCost]

def everyFM : Meter (Formula σ) :=
  ((unitOp f.not).next (someFM ys r)).localOp Formula.not

def everyCost := 1 + someCost ys f.not + 1 + 1

@[simp] theorem everyFM_out : (everyFM ys r f).out = everyF ys r f := by
  simp only [everyFM,Meter.localOp,Meter.next,unitOp,someFM_out,everyF]

theorem everyFM_steps : (everyFM ys r f).steps = everyCost ys f := by
  simp only [everyFM,Meter.localOp,Meter.next,unitOp,someFM_steps,everyCost]
end Blocks

section Distance
variable (xs : List α) (u v : α → σ) (r : Expr σ)

def ltFM : Meter (Formula σ) :=
  Work.foldM .top Formula.and (fun i =>
    let d : Expr σ := .var (u i) - .var (v i)
    unitOp (.and (.lt (0-r) d) (.lt d r))) xs

def leFM : Meter (Formula σ) :=
  Work.foldM .top Formula.and (fun i =>
    let d : Expr σ := .var (u i) - .var (v i)
    unitOp (.and (.le (0-r) d) (.le d r))) xs

@[simp] theorem ltFM_out : (ltFM xs u v r).out = ltF xs u v r := by
  simp only [ltFM,Work.foldM_out,unitOp,ltF,Formula.all]

@[simp] theorem leFM_out : (leFM xs u v r).out = leF xs u v r := by
  simp only [leFM,Work.foldM_out,unitOp,leF,Formula.all]

theorem ltFM_steps : (ltFM xs u v r).steps = loop xs.length 1 := by
  simp only [ltFM,Work.foldM_steps,unitOp,cells_const]

theorem leFM_steps : (leFM xs u v r).steps = loop xs.length 1 := by
  simp only [leFM,Work.foldM_steps,unitOp,cells_const]
end Distance

variable (D : Formula α) (p : Potential α) (a : ℚ)

def levelFM : Meter (Formula (α ⊕ p.Aux)) :=
  ((renameFM Sum.inl D).both p.finiteGraphM Formula.and).both
    p.finiteOutputM fun f e => f.and (.le e (.rat a))

@[simp] theorem levelFM_out : (levelFM D p a).out = levelF D p a := by
  simp only [levelFM,Meter.both,renameFM_out,Potential.finiteGraphM_out,
    Potential.finiteOutputM_out,levelF]

def levelCost := formulaNodes D + (p.buildCost + formulaNodes p.graph + 1) + 1 + 1 + 1

theorem levelFM_steps : (levelFM D p a).steps = levelCost D p := by
  simp only [levelFM,Meter.both,renameFM_steps,Potential.finiteGraphM_steps,
    Potential.finiteOutputM_steps,levelCost]

variable [DecidableEq σ] (u : α → σ) (r : σ)

def memFM : Meter (Formula σ) :=
  let lifted := (levelFM D p a).next (renameFM (Sum.elim (Sum.inr ∘ u) Sum.inl))
  (p.finiteAuxM.both lifted Prod.mk).next fun z => someFM z.1 r z.2

def memCost :=
  let f := levelF D p a
  let body := f.rename (Sum.elim (Sum.inr ∘ u) Sum.inl)
  (4*p.size + 4) + (levelCost D p + formulaNodes f + 1) + 1 +
    someCost (List.finRange p.size) body + 1

@[simp] theorem memFM_out : (memFM D p a u r).out = memF D p a u r := by
  simp only [memFM,Meter.next,Meter.both,levelFM_out,renameFM_out,
    Potential.finiteAuxM_out,someFM_out,memF]

theorem memFM_steps : (memFM D p a u r).steps = memCost D p a u := by
  simp only [memFM,Meter.next,Meter.both,levelFM_out,levelFM_steps,renameFM_out,
    renameFM_steps,Potential.finiteAuxM_out,Potential.finiteAuxM_steps,someFM_steps,memCost]

assert_kernel_only someFM_out
assert_kernel_only someFM_steps
assert_kernel_only everyFM_out
assert_kernel_only everyFM_steps
assert_kernel_only ltFM_steps
assert_kernel_only leFM_steps
assert_kernel_only levelFM_steps
assert_kernel_only memFM_out
assert_kernel_only memFM_steps

end TetraStereo.Combinatorics.Universal.Energy.Scale
