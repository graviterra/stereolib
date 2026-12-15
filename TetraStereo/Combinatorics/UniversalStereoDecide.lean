import TetraStereo.Combinatorics.UniversalStereo
import TetraStereo.Combinatorics.UniversalDecide

/-!
# Decision and rational witness checking for mixed constraints

The general real decision uses all three coordinates per atom.
A supplied rational placement can be checked directly, without
running elimination. Its correctness uses the same real semantics.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open HexagonStrip Universal UniversalCarbon
open scoped InnerProductSpace

variable {I : Type} [DecidableEq I]

def solve (atoms : List I) (cs : List (Constraint I)) : Bool :=
  decideSat (coordinates atoms) (compile atoms cs)

theorem solve_iff (atoms : List I) (cs : List (Constraint I)) (full : ∀ i, i ∈ atoms) :
    solve atoms cs = true ↔ ∃ p, Realizes cs p := by
  rw [solve,decideSat_iff _ _ (covers_coordinates atoms full),existence_iff _ _ full]

theorem rejected_iff (atoms : List I) (cs : List (Constraint I)) (full : ∀ i, i ∈ atoms) :
    solve atoms cs = false ↔ ∀ p, ¬ Realizes cs p := by
  rw [← Bool.not_eq_true,solve_iff _ _ full,not_exists]

def check (atoms : List I) (cs : List (Constraint I)) (q : Coord I → ℚ) : Bool :=
  (compile atoms cs).check q

theorem check_iff (atoms : List I) (cs : List (Constraint I)) (q : Coord I → ℚ)
    (full : ∀ i, i ∈ atoms) :
    check atoms cs q = true ↔ Realizes cs (decode (fun x => ↑(q x))) := by
  rw [check,Formula.check_iff,compile_iff _ _ _ full]

theorem check_implies_solve (atoms : List I) (cs : List (Constraint I)) (q : Coord I → ℚ)
    (full : ∀ i, i ∈ atoms) (h : check atoms cs q = true) : solve atoms cs = true :=
  (solve_iff atoms cs full).mpr ⟨_,(check_iff atoms cs q full).mp h⟩

assert_kernel_only solve_iff
assert_kernel_only rejected_iff
assert_kernel_only check_iff
assert_kernel_only check_implies_solve

end TetraStereo.Combinatorics.UniversalStereo
