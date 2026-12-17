import TetraStereo.OneCenter.ExplicitHydrogens
import TetraStereo.Combinatorics.UniversalStereoDecide

/-! # Bond and nonbond intervals from a molecular graph, with one variable per atom -/
namespace TetraStereo.Combinatorics.UniversalStereo.MolPairs
open TetraStereo.OneCenter HexagonStrip

/-- Arguments are the smaller index, larger index and normalized bond order.
An order of zero is a nonbond. Length units are fixed by the caller. -/
abbrev Law := ℕ → ℕ → ℕ → Band

def Holds (m : RawMolecule) (law : Law) (p : Fin m.atomCount → V) : Prop :=
  ∀ i j : Fin m.atomCount, i < j →
    (law i.val j.val (m.bondOrder i.val j.val)).contains ‖p i - p j‖

def pair (m : RawMolecule) (law : Law) (i j : Fin m.atomCount) : Constraint (Fin m.atomCount) :=
  let order := m.bondOrder i j
  let b := law i j order
  if order = 0 then .nonbond i j b else .bond i j b

def constraints (m : RawMolecule) (law : Law) : List (Constraint (Fin m.atomCount)) :=
  (List.finRange m.atomCount).flatMap fun i =>
    ((List.finRange m.atomCount).filter fun j => decide (i < j)).map (pair m law i)

theorem pair_iff (m : RawMolecule) (law : Law) (p : Fin m.atomCount → V) (i j) :
    (pair m law i j).Holds p ↔
      (law i.val j.val (m.bondOrder i.val j.val)).contains ‖p i - p j‖ := by
  unfold pair
  dsimp only
  split <;> rfl

theorem constraints_iff (m : RawMolecule) (law : Law) (p : Fin m.atomCount → V) :
    (∀ c ∈ constraints m law, c.Holds p) ↔ Holds m law p := by
  simp only [constraints, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h i j lt
    exact (pair_iff _ _ _ _ _).mp (h _ ⟨i,j,lt,rfl⟩)
  · rintro h _ ⟨i,j,lt,rfl⟩
    exact (pair_iff _ _ _ _ _).mpr (h i j lt)

theorem positive_injective (m : RawMolecule) (law : Law) (p : Fin m.atomCount → V)
    (positive : ∀ i j : Fin m.atomCount, i < j →
      ¬ (law i j (m.bondOrder i j)).contains 0)
    (h : Holds m law p) : Function.Injective p := by
  have diff (i j : Fin m.atomCount) (lt : i < j) : p i ≠ p j := by
    intro eq
    have ok := h i j lt
    rw [eq,sub_self,norm_zero] at ok
    exact positive i j lt ok
  intro i j e
  exact le_antisymm (le_of_not_gt fun lt => diff j i lt e.symm)
    (le_of_not_gt fun lt => diff i j lt e)

assert_kernel_only pair_iff
assert_kernel_only constraints_iff
assert_kernel_only positive_injective

end TetraStereo.Combinatorics.UniversalStereo.MolPairs
