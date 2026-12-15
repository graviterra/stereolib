import TetraStereo.Combinatorics.UniversalContactSolve
import TetraStereo.Combinatorics.UniversalContactPairs

/-!
# Strict upper bounds from repeated tip parameters

Opposite parity is the only choice for distinct tips with equal parameters.
Testing the pair gate with this parity isolates the strict geometric bound
without assigning signs. The nested traversal charges every ordered pair,
including the diagonal and any repetitions in the input list.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data
open HexagonCage.Runtime

variable {J E : Type} [DecidableEq J] (D : Data J E)

def strictM (s : ℚ) : Meter Bool :=
  forAll D.xs fun x => forAll D.xs fun y => D.pairM s 0 (.inr (x,y)) false

theorem strictM_steps (s : ℚ) :
    (D.strictM s).steps = D.xs.length * (10 * D.xs.length + 2) + 1 := by
  have pair (x y : J) : (D.pairM s 0 (.inr (x,y)) false).steps = 9 := rfl
  simp only [strictM,forAll,pair,cells_const,loop]
  ring

variable {D}

theorem strictM_iff (h : D.Listed) (s : ℚ) :
    (D.strictM s).out = true ↔
      ∀ x y, x ≠ y → D.K x = D.K y → (s:ℝ) < 4 - D.K x := by
  simp only [strictM,forAll,List.all_eq_true,h.2,forall_const,pairM_test,
    and_iff_left (show false ≠ true by decide)]

assert_kernel_only strictM_iff
assert_kernel_only strictM_steps
end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
