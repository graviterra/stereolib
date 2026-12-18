import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteReflect

/-! # Removing a family of isolated spins and detecting a correlated pair -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

def Separated (u : Rays) (A : Mask) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → inner (u i) (u j) = 0

theorem Separated.mono (h : Separated u A) (t : T ⊆ A) : Separated u T :=
  fun i a j b => h i (t a) j (t b)

theorem Separated.clear (h : Separated u A)
    (d : ∀ i ∈ A, ∀ j ∈ T, inner (u i) (u j) = 0) :
    probe u (A ∪ T) = probe u T := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A e ih =>
    rw [insert_union]
    have p := ih (h.mono (subset_insert _ _))
      (fun k a => d k (mem_insert_of_mem a))
    by_cases a : i ∈ A ∪ T
    · rwa [insert_eq_of_mem a]
    apply (reflection a _).trans p
    intro j b
    rcases mem_union.mp b with k|k
    · exact h i (mem_insert_self _ _) j (mem_insert_of_mem k)
        (by rintro rfl; exact e k)
    exact d i (mem_insert_self _ _) j k

theorem empty_zero (u : Rays) : probe u ∅ = 0 := by
  simp [probe,D,value,half_one]
  norm_num

theorem Separated.zero (h : Separated u A) : probe u A = 0 := by
  simpa only [union_empty] using
    (h.clear (T := ∅) (by simp)).trans (empty_zero u)

theorem singleton_zero (u : Rays) (i) : probe u {i} = 0 := by
  exact Separated.zero (by simp [Separated])

theorem detect (p : i ≠ j) (t : probe u {i,j} = 0) : inner (u i) (u j) = 0 := by
  apply pair_zero p
  rw [pure_insert _ _ _ (notMem_empty i) (by simp [p])]
  change Batch.pure u {i} (insert j ∅) - Batch.pure u ∅ (insert j ∅) = 0
  rw [pure_insert _ _ _ (by simp [p.symm]) (notMem_empty j),
    pure_insert _ _ _ (notMem_empty j) (notMem_empty j)]
  have z (A) : Batch.pure u A ∅ = probe u A := by
    apply congrArg D; funext k; simp [slots]
  simp only [z,insert_empty_eq]
  rw [show ({j,i} : Mask) = {i,j} by exact Finset.pair_comm _ _,
    t,singleton_zero,singleton_zero,empty_zero]
  norm_num

assert_kernel_only Separated.clear
assert_kernel_only detect

end
end TetraStereo.Clar.Affinity.Route
