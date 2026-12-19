import TetraStereo.Combinatorics.UniversalMolJointGraph
import TetraStereo.Combinatorics.UniversalChoiceMeter
import TetraStereo.Combinatorics.UniversalMeterJoinSyntax

/-!
# Arithmetic RAM costs of line construction and scalar specialization

Charge root decoding, lifting into three variables, all substitutions,
one elimination and a final renaming. Each integer specialization then
pays two syntax traversals plus the cost of exact scalar selection.
The fixed-size intercept expression is shared at each substitution.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Cell Universal.Work HexagonCage.Runtime

def incidenceM (c d : RootCode) : Meter (Formula (Fin 3)) :=
  ((Choice.pinM 2 c).next (substFM (fun _ => unitOp interceptExpr))).both
    (Choice.pinM 2 d) Formula.and

def incidenceCost (c d : RootCode) :=
  Choice.pinCost c + formulaNodes (Choice.pin (2 : Fin 3) c) + 1 + Choice.pinCost d + 1

@[simp] theorem incidenceM_out (c d : RootCode) : (incidenceM c d).out = incidence c d := by
  simp only [incidenceM,Meter.both,Meter.next,Choice.pinM_out,substFM_out,unitOp,incidence]

theorem incidenceM_steps (c d : RootCode) : (incidenceM c d).steps = incidenceCost c d := by
  have fee (_ : Fin 3) : (unitOp interceptExpr).steps = 0+1 := rfl
  simp only [incidenceM,Meter.both,Meter.next,Choice.pinM_out,Choice.pinM_steps,incidenceCost,
    substFM_steps (a := fun _ => unitOp interceptExpr) fee,Nat.mul_zero,Nat.add_zero]

def graphM (c d : RootCode) : Meter (Formula (Fin 2)) :=
  ((incidenceM c d).next (eliminateM 2)).next (renameFM ![0,1,0])

def graphCost (c d : RootCode) :=
  incidenceCost c d + stageCost 2 (incidence c d) + 1 +
    formulaNodes (eliminate 2 (incidence c d)) + 1

@[simp] theorem graphM_out (c d : RootCode) : (graphM c d).out = graph c d := by
  simp only [graphM,Meter.next,incidenceM_out,eliminateM_out,renameFM_out,graph]

theorem graphM_steps (c d : RootCode) : (graphM c d).steps = graphCost c d := by
  simp only [graphM,Meter.next,incidenceM_out,incidenceM_steps,eliminateM_out,
    eliminateM_steps,renameFM_steps,graphCost]

def atIndexM (f : Formula (Fin 2)) (b : ℕ) : Meter (Formula Unit) :=
  (substFM (fun i => unitOp (fixed b i)) f).next (renameFM (fun _ => ()))

def atIndexCost (f : Formula (Fin 2)) (b : ℕ) :=
  formulaNodes f + formulaNodes (Join.substF (fixed b) f) + 1

@[simp] theorem atIndexM_out (f : Formula (Fin 2)) (b : ℕ) : (atIndexM f b).out = atIndex f b := by
  simp only [atIndexM,Meter.next,substFM_out,renameFM_out,unitOp,atIndex]

theorem atIndexM_steps (f : Formula (Fin 2)) (b : ℕ) :
    (atIndexM f b).steps = atIndexCost f b := by
  have fee (i : Fin 2) : (unitOp (fixed b i)).steps = 0+1 := rfl
  simp only [atIndexM,Meter.next,substFM_out,substFM_steps (a := fun i => unitOp (fixed b i)) fee,
    Nat.mul_zero,Nat.add_zero,renameFM_steps,atIndexCost]
  rfl

def pinAtM (f : Formula (Fin 2)) (b : ℕ) : Meter RootCode :=
  (atIndexM f b).next Choice.pickCodeM

def pinAtCost (f : Formula (Fin 2)) (b : ℕ) :=
  atIndexCost f b + Choice.pickCodeCost (atIndex f b) + 1

@[simp] theorem pinAtM_out (f : Formula (Fin 2)) (b : ℕ) : (pinAtM f b).out = pinAt f b := by
  simp only [pinAtM,Meter.next,atIndexM_out,Choice.pickCodeM_out,pinAt]

theorem pinAtM_steps (f : Formula (Fin 2)) (b : ℕ) : (pinAtM f b).steps = pinAtCost f b := by
  simp only [pinAtM,Meter.next,atIndexM_out,atIndexM_steps,Choice.pickCodeM_steps,pinAtCost]

assert_kernel_only incidenceM_out
assert_kernel_only incidenceM_steps
assert_kernel_only graphM_out
assert_kernel_only graphM_steps
assert_kernel_only atIndexM_out
assert_kernel_only atIndexM_steps
assert_kernel_only pinAtM_out
assert_kernel_only pinAtM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
