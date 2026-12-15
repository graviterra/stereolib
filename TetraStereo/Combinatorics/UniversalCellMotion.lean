import TetraStereo.Combinatorics.UniversalCellCover
import TetraStereo.Combinatorics.UniversalCellGraph
import TetraStereo.Combinatorics.UniversalEnergyConnectivity

/-!
# Eliminate a path quantifier, leaving every parameter free

The output is ordinary quantifier-free polynomial syntax. This permits
composition with Boolean operations, scalar quantifiers and further
path quantifiers. Variables on the left move, parameters on the right
retain one assignment throughout a path. There are no assumptions on
compactness, local closedness, dimension of the solution set, or the
presence of the endpoints in the domain.
-/
namespace TetraStereo.Combinatorics.Universal.Cell
open Energy Energy.ComponentCount Set

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  (xs : List α) (f : Formula (α ⊕ β)) (x y : α → Expr β) (r : β)

def motion := connect xs (cover r xs f) x y r

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem motion_component (b : β → ℝ) :
    (motion xs f x y r).Holds b ↔
      (fun i => (y i).eval b) ∈ connectedComponentIn (fibre f b) (fun i => (x i).eval b) := by
  have h := cover_spec r f xs b full
  rw [motion,connect_iff xs _ x y r b full h.pieces,h.union]

theorem motion_iff (b : β → ℝ) :
    (motion xs f x y r).Holds b ↔
      JoinedIn (fibre f b) (fun i => (x i).eval b) (fun i => (y i).eval b) := by
  rw [motion_component xs f x y r full b]
  haveI := fibre_locPath xs f full b
  by_cases hx : (fun i => (x i).eval b) ∈ fibre f b
  · by_cases hy : (fun i => (y i).eval b) ∈ fibre f b
    · exact (joinedIn_iff_component hx hy).symm
    exact ⟨fun h => (hy (connectedComponentIn_subset _ _ h)).elim,fun h => (hy h.target_mem).elim⟩
  rw [connectedComponentIn_eq_empty hx]
  exact ⟨fun h => h.elim,fun h => (hx h.source_mem).elim⟩

theorem motion_check (b : β → ℚ) :
    (motion xs f x y r).check b = true ↔
      JoinedIn (fibre f (realPoint b)) (fun i => (x i).eval (realPoint b))
        (fun i => (y i).eval (realPoint b)) := by
  rw [Formula.check_iff]
  exact motion_iff xs f x y r full _

assert_kernel_only motion_component
assert_kernel_only motion_iff
assert_kernel_only motion_check
end TetraStereo.Combinatorics.Universal.Cell
