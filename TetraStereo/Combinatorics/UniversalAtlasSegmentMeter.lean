import TetraStereo.Combinatorics.UniversalAtlasSegment
import TetraStereo.Combinatorics.UniversalMeterRows

/-!
# Refining one disjointness test to arithmetic RAM steps

The constant test formula is supplied once. Prepare nine rational
inner products, store the three rows, then evaluate every syntax node
of the formula. Each input distance is directly indexed. The count
uses the eager arithmetic convention and excludes bit complexity.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas

open Universal HexagonCage.Runtime

variable {I : Type} (D : I → I → ℚ) (a b c d : I)

namespace Segment

private def dotM (i j k l : I) : Meter ℚ :=
  (((unitOp (D i l + D j k)).localOp (· - D i k)).localOp (· - D j l)).localOp (· / 2)

private def rowM (i j : I) : Meter (Fin 3 → ℚ) :=
  (dotM D b a i j).next fun u =>
  (dotM D d c i j).next fun v =>
  (dotM D c a i j).localOp fun w => ![u,v,w]

def tableM : Meter (Fin 3 → Fin 3 → ℚ) :=
  (rowM D a b c d b a).next fun u =>
  (rowM D a b c d d c).next fun v =>
  (rowM D a b c d c a).localOp fun w => ![u,v,w]

theorem tableM_out :
    (fun r : Slot => (tableM D a b c d).out r.1 r.2) = entries D a b c d := by
  funext r
  obtain ⟨i,j⟩ := r
  fin_cases i <;> fin_cases j <;> rfl

theorem tableM_steps : (tableM D a b c d).steps = 48 := rfl

theorem test_nodes : Work.formulaNodes test = 1994 := by decide +kernel

end Segment

def separatedM : Meter Bool :=
  (Segment.tableM D a b c d).next fun t =>
    Work.checkM (fun r : Segment.Slot => t r.1 r.2) Segment.test

theorem separatedM_out : (separatedM D a b c d).out = separatedQ D a b c d := by
  simp only [separatedM,Meter.next,Work.checkM_out,Segment.tableM_out,separatedQ]

theorem separatedM_steps : (separatedM D a b c d).steps = 2043 := by
  simp only [separatedM,Meter.next,Segment.tableM_steps,Work.checkM_steps,Segment.test_nodes]

namespace Segment

private def square (i j : Fin 4) : ℚ :=
  let x : Fin 4 → ℚ := ![0,1,0,1]
  let y : Fin 4 → ℚ := ![0,0,1,1]
  (x i-x j)^2 + (y i-y j)^2

/-- Disjoint parallel sides, crossing diagonals, a common endpoint,
and a degenerate segment reduced to a point off the second segment. -/
theorem replay :
    separatedQ square 0 1 2 3 = true ∧
    separatedQ square 0 3 1 2 = false ∧
    separatedQ square 0 1 1 3 = false ∧
    separatedQ square 0 0 1 3 = true := by
  decide +kernel

end Segment

assert_kernel_only Segment.tableM_out
assert_kernel_only Segment.tableM_steps
assert_kernel_only Segment.test_nodes
assert_kernel_only separatedM_out
assert_kernel_only separatedM_steps
assert_kernel_only Segment.replay

end TetraStereo.Combinatorics.UniversalStereo.Atlas
