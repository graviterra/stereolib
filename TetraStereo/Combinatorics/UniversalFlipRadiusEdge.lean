import TetraStereo.Combinatorics.UniversalFlipRadius

/-!
# The longest possible side of a closed polygon

Cyclic relabelling preserves the sum of the vertices, so the sum of
the oriented sides vanishes. Each side is therefore bounded by the
sum of all the other side lengths. No simplicity assumption is used.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open HexagonStrip
variable {n : ℕ}

theorem no_long_edge (p : Fin (n+3) → V) (i : Fin (n+3)) :
    2*‖p i-p (i+1)‖ ≤ ∑ j, ‖p j-p (j+1)‖ := by
  have shifted : (∑ j, p (j+1)) = ∑ j, p j :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (n+3))) p
  have closed : (∑ j, (p j-p (j+1))) = 0 := by
    rw [Finset.sum_sub_distrib,shifted,sub_self]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at closed
  have rest := norm_sum_le (Finset.univ.erase i) (fun j => p j-p (j+1))
  rw [eq_neg_of_add_eq_zero_left closed,norm_neg] at rest
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),two_mul]
  exact add_le_add_left rest _

theorem admissible_of_pose (p : Fin (n+3) → V) (hne : ∀ i, p i ≠ p (i+1)) :
    Admissible (fun i => ‖p i-p (i+1)‖) := fun i =>
  ⟨norm_pos_iff.mpr (sub_ne_zero.mpr (hne i)),no_long_edge p i⟩

assert_kernel_only no_long_edge
assert_kernel_only admissible_of_pose

end TetraStereo.Combinatorics.Universal.Flip.Cone
