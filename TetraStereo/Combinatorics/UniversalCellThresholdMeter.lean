import TetraStereo.Combinatorics.UniversalCellThreshold
import TetraStereo.Combinatorics.UniversalEnergyComponentCount
import TetraStereo.Combinatorics.UniversalEnergyScaleMeterBasic

/-!
# Arithmetic work for the free energy level and endpoint

The level construction eliminates only the potential's gate names.
The endpoint formula is computed once and shared with the second
satisfiability test. Both tests run even if the family is empty.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open HexagonCage.Runtime Work Energy Energy.Scale

section Family
variable {α : Type} [DecidableEq α] (D : Formula α) (p : Potential α)

private def readLevel : α ⊕ p.Aux → p.Aux ⊕ (α ⊕ Unit) :=
  Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl

def levelFamilyM : Meter (Formula (α ⊕ Unit)) :=
  let graph := ((renameFM Sum.inl D).both p.finiteGraphM Formula.and).next
    (renameFM (readLevel p))
  let output := p.finiteOutputM.next (renameEM (readLevel p))
  let body := graph.both output fun g e => g.and (.le e (.var (.inr (.inr ()))))
  (p.finiteAuxM.both body Prod.mk).next fun z => someFM z.1 (.inr ()) z.2

def levelFamilyCost :=
  let g := (D.rename Sum.inl).and p.finiteGraph
  let e := p.finiteOutput
  let body := (g.rename (readLevel p)).and
    (.le (e.rename (readLevel p)) (.var (.inr (.inr ()))))
  let graph := formulaNodes D + (p.buildCost + formulaNodes p.graph + 1) + 1 +
    formulaNodes g + 1
  let output := 1 + exprNodes e + 1
  (4*p.size + 4) + (graph + output + 1) + 1 +
    someCost (List.finRange p.size) body + 1

@[simp] theorem levelFamilyM_out : (levelFamilyM D p).out = levelFamily D p := by
  simp only [levelFamilyM,Meter.both,Meter.next,Potential.finiteGraphM_out,
    Potential.finiteOutputM_out,Potential.finiteAuxM_out,renameFM_out,renameEM_out,
    someFM_out,levelFamily,Param.member,readLevel]

theorem levelFamilyM_steps : (levelFamilyM D p).steps = levelFamilyCost D p := by
  simp only [levelFamilyM,Meter.both,Meter.next,Potential.finiteGraphM_out,
    Potential.finiteOutputM_out,Potential.finiteAuxM_out,renameFM_out,renameEM_out,
    Potential.finiteGraphM_steps,Potential.finiteOutputM_steps,Potential.finiteAuxM_steps,
    renameFM_steps,renameEM_steps,someFM_steps,levelFamilyCost]

end Family

variable (f : Formula Unit)

private def counterexample (trial : Formula Bool) : Formula Bool :=
  ((trial.imp (.le (.var false) (.var true))).and
    ((Formula.lt (.var false) (.var true)).imp trial)).not

def boundaryM : Meter (Formula Unit) :=
  let trial := (renameFM (fun _ => true) f).localOp counterexample
  ((trial.next (eliminateM true)).localOp Formula.not).next (renameFM (fun _ => ()))

def boundaryCost :=
  let g := counterexample (f.rename (fun _ => true))
  formulaNodes f + 1 + stageCost true g + 1 + 1 + formulaNodes (eliminate true g).not + 1

@[simp] theorem boundaryM_out : (boundaryM f).out = boundary f := by
  simp only [boundaryM,Meter.next,Meter.localOp,renameFM_out,eliminateM_out,
    counterexample,boundary]

theorem boundaryM_steps : (boundaryM f).steps = boundaryCost f := by
  simp only [boundaryM,Meter.next,Meter.localOp,renameFM_out,eliminateM_out,
    renameFM_steps,eliminateM_steps,boundaryCost]

/-- Return the tag and endpoint for a family already known to be upward
closed and bounded below. This does not run the optional validity test. -/
def reportM : Meter (Threshold × Formula Unit) :=
  (boundaryM f).next fun b =>
    (decideSatM [()] f).both ((unitOp (b.and f)).next (decideSatM [()])) fun any atEnd =>
      (if any then if atEnd then .attained else .unattained else .unreachable,b)

def reportCost :=
  boundaryCost f + (work [()] f + (1 + work [()] ((boundary f).and f) + 1) + 1) + 1

@[simp] theorem reportM_out : (reportM f).out = (classify f,boundary f) := by
  simp only [reportM,Meter.next,Meter.both,unitOp,boundaryM_out,decideSatM_out,classify]

theorem reportM_steps : (reportM f).steps = reportCost f := by
  simp only [reportM,Meter.next,Meter.both,unitOp,boundaryM_out,boundaryM_steps,
    decideSatM_steps,reportCost]

assert_kernel_only levelFamilyM_out
assert_kernel_only levelFamilyM_steps
assert_kernel_only boundaryM_out
assert_kernel_only boundaryM_steps
assert_kernel_only reportM_out
assert_kernel_only reportM_steps

end TetraStereo.Combinatorics.Universal.Cell
