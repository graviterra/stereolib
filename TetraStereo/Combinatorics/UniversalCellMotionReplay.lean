import TetraStereo.Combinatorics.UniversalCellCoverMeter

/-!
# Small executable checks of parametric motion

For a singleton cover the only graph edge is a self-loop. Removing
that loop cannot change the result, even if the cell is empty at some
parameters. This avoids three quantified blocks for a redundant test.
Larger covers use the unchanged graph compiler.
-/
namespace TetraStereo.Combinatorics.Universal.Cell.MotionReplay

open HexagonCage.Runtime

variable {α β : Type} [DecidableEq α] [DecidableEq β] (r : β) (xs : List α)
  (f : Formula (α ⊕ β)) (x y : α → Expr β)

def shortcut : List (Formula (α ⊕ β)) → Meter (Formula β)
  | [c] => (endpointFM x r c).both (endpointFM y r c) Formula.and
  | cs => connectM xs cs x y r

omit [DecidableEq β] in
private theorem singleton (s e t : Formula β) (b : β → ℝ) :
    (s.and t).Holds b ↔ (Cover.dot (Cover.propagate [s] [[e]] 1) [t]).Holds b := by
  simp [Cover.dot,Cover.propagate]
  tauto

theorem shortcut_iff (cs : List (Formula (α ⊕ β))) (b : β → ℝ) :
    (shortcut r xs x y cs).out.Holds b ↔ (connect xs cs x y r).Holds b := by
  match cs with
  | [] => simp [shortcut]
  | c::d::cs => simp [shortcut]
  | [c] =>
    simp only [shortcut,Meter.both,endpointFM_out]
    exact singleton (endpointF x r c) (edgeF xs r c c) (endpointF y r c) b

def runM := (coverM r xs f).next (shortcut r xs x y)

theorem runM_iff (b : β → ℝ) :
    (runM r xs f x y).out.Holds b ↔ (motionM r xs f x y).out.Holds b := by
  simp only [runM,Meter.next,coverM_out,shortcut_iff,motionM_out,motion]

theorem check_eq (b : β → ℚ) :
    (runM r xs f x y).out.check b = (motionM r xs f x y).out.check b := by
  rw [Bool.eq_iff_iff,Formula.check_iff,Formula.check_iff,runM_iff]

assert_kernel_only shortcut_iff
assert_kernel_only runM_iff
assert_kernel_only check_eq

-- Raw generic construction, including the self-loop.
private def trivialTest := motionM () [] (.top : Formula (Empty ⊕ Unit)) Empty.elim Empty.elim
#guard trivialTest.out.check (fun _ => 0)
#guard trivialTest.steps == 165

-- Suppress just the redundant loop.
private def gate : Formula (Empty ⊕ Unit) := .lt 0 (.var (.inr ()))
private def gateTest := runM () [] gate Empty.elim Empty.elim
#guard gateTest.out.check (fun _ => 1)
#guard !gateTest.out.check (fun _ => 0)
#guard !gateTest.out.check (fun _ => -1)
#guard gateTest.steps == 19

private def line : Formula (Unit ⊕ Unit) := .top
private def lineTest := runM () [()] line (fun _ => .rat (-1)) (fun _ => .rat 2)
#guard lineTest.out.check (fun _ => 0)
#guard lineTest.steps == 88
#guard (coverM () [()] line).steps == 64

-- Genuine sign-dependent one-dimensional decomposition.
private def positive : Formula (Unit ⊕ Unit) := .lt 0 (.var (.inl ()))
private def positiveCover := coverM () [()] positive
private def sampled (a : ℚ) :=
  positiveCover.out.any fun c => c.check (Sum.elim (fun _ => a) (fun _ => 0))
#guard positiveCover.steps == 277624
#guard positiveCover.out.length == 9
#guard sampled 1
#guard !sampled 0
#guard !sampled (-1)

-- A symbolic graph with two edges, the first gated by a parameter.
private def twoLinks (n : ℕ) : Formula Unit :=
  let g : Formula Unit := .lt 0 (.var ())
  let rows := [[.bot,g,.bot],[g,.bot,.top],[.bot,.top,.bot]]
  Cover.dot (Cover.propagateM [.top,.bot,.bot] rows n).out [.bot,.bot,.top]
#guard !(twoLinks 1).check (fun _ => 1)
#guard (twoLinks 2).check (fun _ => 1)
#guard !(twoLinks 2).check (fun _ => 0)

end TetraStereo.Combinatorics.Universal.Cell.MotionReplay
