import TetraStereo.Replication.GraphOrder

/-!
# Reversing a weighted path count

Expand the product of the forward and backward path counts at each
vertex. The two expansions have the same edge terms by symmetry.
Cancel them to compare the singleton contributions.
-/

namespace Replication.GraphMargin
open Finset

variable {I : Type*} [Fintype I]

private theorem path_product (G : Graph I) (f g : I → ℕ) :
    (∑ i, paths G f i * paths G g i) =
      (∑ i, paths G g i) + ∑ i, ∑ j,
        if f j < f i then G.q i j * paths G f j * paths G g i else 0 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [paths, add_mul, one_mul, sum_mul]
  apply congrArg (paths G g i + ·)
  refine sum_congr rfl fun j _ => ?_
  by_cases h : f j < f i <;> simp [h]

/-- Reversing all strict comparisons preserves the total weighted path
count. Ties and an empty vertex set are allowed. -/
theorem reverse_cost (G : Graph I) (f : I → ℕ) :
    ∃ g : I → ℕ, (∀ i j, g i < g j ↔ f j < f i) ∧
      (∑ i, paths G g i) = ∑ i, paths G f i := by
  let g := fun i => (∑ j, f j) - f i
  have bound (i : I) : f i ≤ ∑ j, f j :=
    single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have rev (i j : I) : g i < g j ↔ f j < f i := by
    unfold g
    have hi := bound i
    have hj := bound j
    omega
  refine ⟨g, rev, ?_⟩
  have eq : (∑ i, paths G f i * paths G g i) =
      ∑ i, paths G g i * paths G f i :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [path_product G f g, path_product G g f] at eq
  have edge :
      (∑ i, ∑ j, if f j < f i then G.q i j * paths G f j * paths G g i else 0) =
      ∑ i, ∑ j, if g j < g i then G.q i j * paths G g j * paths G f i else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [rev, G.symm j i, mul_right_comm (G.q i j) (paths G f i)]
  rw [edge] at eq
  exact Nat.add_right_cancel eq

#print axioms reverse_cost
end Replication.GraphMargin
