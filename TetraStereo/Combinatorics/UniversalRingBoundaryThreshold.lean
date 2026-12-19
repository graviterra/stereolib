import TetraStereo.Combinatorics.UniversalRingBoundaryScalar
import Mathlib.Data.Finset.Powerset

/-!
# Counting retained symmetries by scalar ambient boundaries

For threshold k, sum the nonnegative gap products over all subsets of
size |A|+1-k. Each product vanishes exactly when some candidate in its
subset survives. All subsets of this size contain a survivor precisely
when there are at least k survivors in A. The scaling exponent is
4(|A|+1-k), positive for thresholds from zero through |A|.

The boundary for each threshold is taken in its own scalar output
space. The joint vector of all these readings can have a different
ambient frontier.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open HexagonStrip Set Topology
noncomputable section

variable {I : Type} [Fintype I] (edge : I → I → Prop) (A : Finset (Equiv.Perm I))

open scoped Classical in
def bondFixes (p : I → V) : Finset (Equiv.Perm I) :=
  A.filter (fun g => ∀ i j, edge i j → ‖p (g i) - p (g j)‖^2 = ‖p i - p j‖^2)

variable (k : ℕ)

def bondThreshold (p : I → V) : ℝ :=
  ∑ B ∈ A.powersetCard (A.card + 1 - k), bondGap edge B p

theorem bondThreshold_nonneg (p : I → V) : 0 ≤ bondThreshold edge A k p :=
  Finset.sum_nonneg fun B _ => bondGap_nonneg edge B p

theorem bondThreshold_continuous : Continuous (bondThreshold edge A k) := by
  unfold bondThreshold
  exact continuous_finset_sum _ (fun B _ => bondGap_continuous edge B)

theorem bondThreshold_scale (p : I → V) (t : ℝ) (ht : 0 ≤ t) :
    bondThreshold edge A k (t • p) = t^(4*(A.card + 1 - k)) * bondThreshold edge A k p := by
  rw [bondThreshold, bondThreshold, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  rw [bondGap_scale edge B p t ht, (Finset.mem_powersetCard.mp hB).2]

theorem bondThreshold_eq_zero (p : I → V) :
    bondThreshold edge A k p = 0 ↔ k ≤ (bondFixes edge A p).card := by
  classical
  let good := fun g : Equiv.Perm I => ∀ i j, edge i j →
    ‖p (g i) - p (g j)‖^2 = ‖p i - p j‖^2
  let bad := A.filter fun g => ¬ good g
  have split : (bondFixes edge A p).card + bad.card = A.card :=
    Finset.card_filter_add_card_filter_not good
  rw [bondThreshold, Finset.sum_eq_zero_iff_of_nonneg (fun B _ => bondGap_nonneg edge B p)]
  constructor
  · intro h
    by_contra! few
    obtain ⟨B,hB⟩ := Finset.powersetCard_nonempty.mpr
      (by omega : A.card + 1 - k ≤ bad.card)
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hB
    have ok : B ∈ A.powersetCard (A.card + 1 - k) :=
      Finset.mem_powersetCard.mpr ⟨sub.trans (Finset.filter_subset _ _),sz⟩
    obtain ⟨g,hg,survives⟩ := (bondGap_eq_zero edge B p).mp (h B ok)
    exact (Finset.mem_filter.mp (sub hg)).2 survives
  · intro enough B hB
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hB
    rw [bondGap_eq_zero]
    by_contra no
    have le : B ⊆ bad := by
      intro g hg
      exact Finset.mem_filter.mpr ⟨sub hg, fun keep => no ⟨g,hg,keep⟩⟩
    have := Finset.card_le_card le
    omega

theorem bondThreshold_boundary (hk : k ≤ A.card) {U : Set (I → V)} {p : I → V}
    (radial : {t : ℝ | t • p ∈ U} ∈ 𝓝 1) :
    bondThreshold edge A k p ∈ frontier (bondThreshold edge A k '' U) ↔
      k ≤ (bondFixes edge A p).card := by
  rw [homogeneous_boundary _ (bondThreshold_nonneg edge A k) (by omega :
    4*(A.card + 1 - k) ≠ 0) (bondThreshold_scale edge A k) radial,
    bondThreshold_eq_zero]

theorem bondThreshold_frontier_iff (hk : k ≤ A.card) {U : Set (I → V)} (hu : IsOpen U)
    {p : I → V} (hp : p ∈ U) :
    bondThreshold edge A k p ∈ frontier (bondThreshold edge A k '' U) ↔
      k ≤ (bondFixes edge A p).card := by
  have ct : Continuous (fun t : ℝ => t • p) := by fun_prop
  exact bondThreshold_boundary edge A k hk ((hu.preimage ct).mem_nhds (by simpa using hp))

open scoped Classical in
/-- Exactly the first N positive thresholds are at their scalar
frontiers, where N is the number of surviving candidates. -/
theorem bondThreshold_count {U : Set (I → V)} {p : I → V}
    (radial : {t : ℝ | t • p ∈ U} ∈ 𝓝 1) :
    ((Finset.range A.card).filter (fun j =>
      bondThreshold edge A (j+1) p ∈ frontier (bondThreshold edge A (j+1) '' U))).card =
    (bondFixes edge A p).card := by
  classical
  have le : (bondFixes edge A p).card ≤ A.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  suffices h : (Finset.range A.card).filter (fun j =>
      bondThreshold edge A (j+1) p ∈ frontier (bondThreshold edge A (j+1) '' U)) =
      Finset.range (bondFixes edge A p).card by rw [h, Finset.card_range]
  ext j
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  by_cases hj : j < A.card
  · rw [bondThreshold_boundary edge A (j+1) hj radial]
    omega
  · exact ⟨fun t => (hj t.1).elim, fun t => (hj (lt_of_lt_of_le t le)).elim⟩

assert_kernel_only bondThreshold_count
assert_kernel_only bondThreshold_nonneg
assert_kernel_only bondThreshold_continuous
assert_kernel_only bondThreshold_scale
assert_kernel_only bondThreshold_eq_zero
assert_kernel_only bondThreshold_boundary
assert_kernel_only bondThreshold_frontier_iff

end
end TetraStereo.Combinatorics.RingBoundary
