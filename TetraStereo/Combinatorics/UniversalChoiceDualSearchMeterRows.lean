import TetraStereo.Combinatorics.UniversalChoiceDualSearch
import TetraStereo.Combinatorics.UniversalEnergyScaleMeterBasic

/-!
# Eager arithmetic RAM costs for dual formula construction

One fixed-size expression update per measured label in each linear
sum. The budget builds both children at every branch. Every universal
test pays for elimination and the traversal of the generated result.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Dual

variable {I M α : Type}
open Energy.Scale HexagonCage.Runtime Work

/-- Callers use only fixed-size expressions for f. -/
def addRowsM (f : M → Expr α) : List M → Meter (Expr α)
  | [] => unitOp 0
  | m::ms => (addRowsM f ms).localOp (f m + ·)

@[simp] theorem addRowsM_out (f : M → Expr α) (ms : List M) :
    (addRowsM f ms).out = addRows f ms := by
  induction ms <;> simp_all only [addRowsM,addRows,unitOp,Meter.localOp]

theorem addRowsM_steps (f : M → Expr α) (ms : List M) :
    (addRowsM f ms).steps = ms.length + 1 := by
  induction ms <;> simp_all only [addRowsM,unitOp,Meter.localOp,List.length_nil,List.length_cons]

def budgetM : List M → Expr M → Meter (Formula M)
  | [],k => unitOp (.le 0 k)
  | m::ms,k => (budgetM ms (k - .var m)).both (budgetM ms (k + .var m)) Formula.and

def budgetCost : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * budgetCost n + 1

@[simp] theorem budgetM_out (ms : List M) (k : Expr M) : (budgetM ms k).out = budget ms k := by
  induction ms generalizing k <;> simp_all only [budgetM,budget,unitOp,Meter.both]

theorem budgetM_steps (ms : List M) (k : Expr M) :
    (budgetM ms k).steps = budgetCost ms.length := by
  induction ms generalizing k <;>
    simp_all only [budgetM,unitOp,Meter.both,List.length_nil,List.length_cons,budgetCost,two_mul]

theorem budgetCost_pow (n : ℕ) : budgetCost n + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,← ih,budgetCost]
    omega

variable [DecidableEq I] [DecidableEq M]

def forAtomsM (atoms : List I) (ms : List M) (f : Formula (I ⊕ M)) : Meter (Formula M) :=
  match ms with
  | [] => ((emit atoms (fun i => unitOp (Sum.inl i))).next
      (fun names => decideSatM names f.not)).localOp fun bad => if bad then .bot else .top
  | m::_ => everyFM atoms m f

def forAtomsCost (atoms : List I) (ms : List M) (f : Formula (I ⊕ M)) :=
  match ms with
  | [] => loop atoms.length 1 + work (atoms.map Sum.inl) f.not + 1 + 1
  | _::_ => everyCost atoms f

@[simp] theorem forAtomsM_out (atoms : List I) (ms : List M) (f : Formula (I ⊕ M)) :
    (forAtomsM atoms ms f).out = forAtoms atoms ms f := by
  cases ms <;> simp only [forAtomsM,forAtoms,Meter.next,Meter.localOp,emit,unitOp,
    decideSatM_out,everyFM_out]

theorem forAtomsM_steps (atoms : List I) (ms : List M) (f : Formula (I ⊕ M)) :
    (forAtomsM atoms ms f).steps = forAtomsCost atoms ms f := by
  cases ms <;> simp only [forAtomsM,forAtomsCost,Meter.next,Meter.localOp,emit,unitOp,
    decideSatM_steps,cells_const,everyFM_steps]

assert_kernel_only addRowsM_out
assert_kernel_only addRowsM_steps
assert_kernel_only budgetM_out
assert_kernel_only budgetM_steps
assert_kernel_only budgetCost_pow
assert_kernel_only forAtomsM_out
assert_kernel_only forAtomsM_steps

end TetraStereo.Combinatorics.Universal.Choice.Dual
