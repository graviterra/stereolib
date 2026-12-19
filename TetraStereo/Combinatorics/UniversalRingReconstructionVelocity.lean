import TetraStereo.Combinatorics.UniversalRingReconstructionCell

/-!
# Identifying an ordered pair by its relative velocities

The two marked sites move parallel to their separation with coefficients
one and minus two. Their relative speed is maximal only on that pair.
Any stationary third site distinguishes the two endpoints by speed.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Recover
open HexagonStrip
noncomputable section

variable {I : Type} [DecidableEq I]

def weight (i j a : I) : ℝ := if a = i then 1 else if a = j then -2 else 0

def velocity (p : I → V) (i j a : I) : V := weight i j a • (p i - p j)

theorem velocity_entry (p : I → V) (i j a b : I) :
    table (velocity p i j) (a,b) =
      (weight i j a - weight i j b)^2 * ‖p i - p j‖^2 := by
  simp only [table, velocity, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem weight_bound (i j a b : I) :
    (weight i j a - weight i j b)^2 ≤ 9 ∧
    ((weight i j a - weight i j b)^2 = 9 → (a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by
  unfold weight
  split_ifs <;> norm_num <;> tauto

private theorem velocity_peak (p : I → V) {i j : I} (ij : i ≠ j) :
    table (velocity p i j) (i,j) = 9 * ‖p i - p j‖^2 := by
  rw [velocity_entry]
  norm_num [weight, ij.symm]

private theorem velocity_bounded (p : I → V) (i j a b : I) :
    table (velocity p i j) (a,b) ≤ 9 * ‖p i - p j‖^2 := by
  rw [velocity_entry]
  exact mul_le_mul_of_nonneg_right (weight_bound i j a b).1 (sq_nonneg _)

theorem velocity_unique [Fintype I] (hn : 3 ≤ Fintype.card I) {p : I → V}
    (inj : Function.Injective p) {i j k l : I} (ij : i ≠ j) (kl : k ≠ l)
    (eq : table (velocity p i j) = table (velocity p k l)) : i = k ∧ j = l := by
  have nz : 0 < ‖p i - p j‖^2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne ij)))
  have peak : 9 * ‖p i - p j‖^2 = 9 * ‖p k - p l‖^2 := by
    apply le_antisymm
    · rw [← velocity_peak p ij, eq]
      exact velocity_bounded p k l i j
    · rw [← velocity_peak p kl, ← eq]
      exact velocity_bounded p i j k l
  have val : (weight i j k - weight i j l)^2 = 9 := by
    apply mul_right_cancel₀ nz.ne'
    rw [← velocity_entry, eq, velocity_peak p kl, peak]
  rcases (weight_bound i j k l).2 val with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨a.symm,b.symm⟩
  subst k
  subst l
  have size : ({i,j} : Finset I).card < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_le_two hn
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  have e := congrFun eq (i,a)
  rw [velocity_entry, velocity_entry, norm_sub_rev (p j) (p i)] at e
  norm_num [weight, ha.1, ha.2, ij] at e
  linarith

assert_kernel_only velocity_entry
assert_kernel_only velocity_unique

end
end TetraStereo.Combinatorics.RingBoundary.Recover
