import TetraStereo.Combinatorics.UniversalRingBoundaryBondDensity

/-!
# Generic asymmetry of freely placed sites

With at least three sites, every vertex has two distinct partners.
The bond-density theorem therefore applies to the complete distance
table. The hypotheses allow arbitrary site perturbations in three
dimensions. The result alone does not imply generic asymmetry on a
fixed-distance linkage space.
-/

namespace TetraStereo.Combinatorics.RingBoundary
open HexagonStrip

variable {I : Type} [Fintype I]

theorem open_asymmetric :
    IsOpen {p : I → V | ∀ g : Equiv.Perm I,
      (∀ i j, ‖p (g i) - p (g j)‖^2 = ‖p i - p j‖^2) → g = 1} := by
  simpa using open_bond_asymmetric (fun _ _ : I => True)

theorem dense_asymmetric (h : 3 ≤ Fintype.card I) :
    Dense {p : I → V | ∀ g : Equiv.Perm I,
      (∀ i j, ‖p (g i) - p (g j)‖^2 = ‖p i - p j‖^2) → g = 1} := by
  classical
  have rich (i k : I) : ∃ j, True ∧ i ≠ j ∧ j ≠ k := by
    have size : ({i, k} : Finset I).card < (Finset.univ : Finset I).card := by
      have le := Finset.card_insert_le i ({k} : Finset I)
      rw [Finset.card_singleton] at le
      rw [Finset.card_univ]
      exact lt_of_le_of_lt le h
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card size
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact ⟨j,trivial,Ne.symm hj.1,hj.2⟩
  simpa using dense_bond_asymmetric (fun _ _ : I => True) rich

assert_kernel_only open_asymmetric
assert_kernel_only dense_asymmetric

end TetraStereo.Combinatorics.RingBoundary
