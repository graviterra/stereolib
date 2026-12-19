import TetraStereo.Combinatorics.UniversalRingNetworkSensorJoint
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Set.Card

/-!
# Short lists of simultaneous symmetry tests

When the generators are taken from the offered tests, each one that
changes the generated subgroup at least doubles its order.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint

theorem subgroup_doubles {M : Type} [Group M] [Finite M] {H K : Subgroup M}
    (h : H < K) : Nat.card H * 2 ≤ Nat.card K := by
  have lt : Nat.card H < Nat.card K :=
    Set.ncard_lt_ncard (s := (H : Set M)) (t := (K : Set M)) ⟨h.le, h.not_ge⟩
  obtain ⟨k, e⟩ := Subgroup.card_dvd_of_le h.le
  rw [e] at lt ⊢
  exact Nat.mul_le_mul_left _ (by
    by_contra! small
    have u := Nat.mul_le_mul_left (Nat.card H) (show k ≤ 1 by omega)
    rw [Nat.mul_one] at u
    exact lt.not_ge u)

/-- Every offered list contains a sublist generating the same subgroup,
with at most the base-two logarithm of its order many elements. -/
theorem short_generators {M : Type} [Group M] [Finite M] (S : Finset M) :
    ∃ T : Finset M, T ⊆ S ∧ 2 ^ T.card ≤ Nat.card (Subgroup.closure (S : Set M)) ∧
      Subgroup.closure (T : Set M) = Subgroup.closure (S : Set M) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, by simp, rfl⟩
  | @insert g S hg ih =>
    obtain ⟨T, sub, size, eq⟩ := ih
    have inc : Subgroup.closure (S : Set M) ≤ Subgroup.closure (↑(insert g S) : Set M) :=
      Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    rcases inc.eq_or_lt with e|lt
    · exact ⟨T, sub.trans (Finset.subset_insert _ _), e ▸ size, eq.trans e⟩
    refine ⟨insert g T, Finset.insert_subset_insert g sub, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => hg (sub h)), pow_succ]
      exact (Nat.mul_le_mul_right 2 size).trans (subgroup_doubles lt)
    · rw [Finset.coe_insert, Finset.coe_insert, Set.insert_eq, Set.insert_eq,
        Subgroup.closure_union, Subgroup.closure_union, eq]

assert_kernel_only subgroup_doubles
assert_kernel_only short_generators

end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint
