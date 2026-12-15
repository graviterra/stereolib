import TetraStereo.Combinatorics.UniversalPotentialFinite

/-!
# Syntax renaming work

One name lookup and node construction fits a local step for the
fixed-size renamings used by the potential compiler. Arbitrary expensive
callbacks would require a further lookup charge.
-/
namespace TetraStereo.Combinatorics.Universal.Work
open HexagonCage.Runtime
variable {α β : Type} (r : α → β)

def renameEM : Expr α → Meter (Expr β)
  | .var i => unitOp (.var (r i))
  | .rat q => unitOp (.rat q)
  | .add a b => (renameEM a).both (renameEM b) Expr.add
  | .sub a b => (renameEM a).both (renameEM b) Expr.sub
  | .mul a b => (renameEM a).both (renameEM b) Expr.mul

def renameFM : Formula α → Meter (Formula β)
  | .top => unitOp .top
  | .bot => unitOp .bot
  | .eq a b => (renameEM r a).both (renameEM r b) Formula.eq
  | .lt a b => (renameEM r a).both (renameEM r b) Formula.lt
  | .le a b => (renameEM r a).both (renameEM r b) Formula.le
  | .and a b => (renameFM a).both (renameFM b) Formula.and
  | .or a b => (renameFM a).both (renameFM b) Formula.or
  | .not a => (renameFM a).localOp Formula.not

@[simp] theorem renameEM_out (e : Expr α) : (renameEM r e).out = e.rename r := by
  induction e <;> simp_all only [renameEM,Expr.rename,unitOp,Meter.both]

@[simp] theorem renameFM_out (f : Formula α) : (renameFM r f).out = f.rename r := by
  induction f <;> simp_all only [renameFM,Formula.rename,renameEM_out,unitOp,
    Meter.localOp,Meter.both]

theorem renameEM_steps (e : Expr α) : (renameEM r e).steps = exprNodes e := by
  induction e <;> simp_all only [renameEM,exprNodes,unitOp,Meter.both]

theorem renameFM_steps (f : Formula α) : (renameFM r f).steps = formulaNodes f := by
  induction f <;> simp_all only [renameFM,formulaNodes,renameEM_steps,unitOp,
    Meter.localOp,Meter.both]

theorem exprNodes_rename (e : Expr α) : exprNodes (e.rename r) = exprNodes e := by
  induction e <;> simp_all only [Expr.rename,exprNodes]

theorem formulaNodes_rename (f : Formula α) : formulaNodes (f.rename r) = formulaNodes f := by
  induction f <;> simp_all only [Formula.rename,formulaNodes,exprNodes_rename]

assert_kernel_only renameEM_out
assert_kernel_only renameFM_out
assert_kernel_only renameEM_steps
assert_kernel_only renameFM_steps
assert_kernel_only exprNodes_rename
assert_kernel_only formulaNodes_rename
end TetraStereo.Combinatorics.Universal.Work
