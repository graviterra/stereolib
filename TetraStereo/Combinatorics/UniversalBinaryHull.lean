import TetraStereo.Combinatorics.UniversalBinaryHullMove

/-!
# Closed-ball preservation of independence in every open hemisphere

For an initially obtuse graph, an omitted-neighbor convex-hull bound
suffices at equality. A dependence using only one sign cannot lie on
an open side. Splitting a hypothetical dependence of both signs gives
two disjoint weighted groups that would have to coincide after moving.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonStrip Packing
open scoped InnerProductSpace
noncomputable section

variable {I : Type} [Fintype I] {G : Net I} {p q : I → V} {r : ℝ}

namespace Hull

private theorem negative {w : I → ℝ} {i : I} {d : V}
    (on : ∀ j, w j ≠ 0 → ⟪d, q j - q i⟫_ℝ < 0)
    (dep : (∑ j, w j • (q j - q i)) = 0)
    {k : I} (nz : w k ≠ 0) : ∃ j, w j < 0 := by
  by_contra! nn
  have strict : (∑ j, w j * ⟪d, q j - q i⟫_ℝ) < 0 := by
    refine Finset.sum_neg' (fun j _ => ?_) ⟨k, Finset.mem_univ k,
      mul_neg_of_pos_of_neg ((nn k).lt_of_ne nz.symm) (on k nz)⟩
    by_cases h : w j = 0
    · simp [h]
    exact mul_nonpos_of_nonneg_of_nonpos (nn j) (on j h).le
  have e := congrArg (fun x => ⟪d, x⟫_ℝ) dep
  simp only [inner_sum, real_inner_smul_right, inner_zero_right] at e
  exact strict.ne e

private theorem halves (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

theorem mixed_dependence {w : I → ℝ} {i : I} {d : V}
    (on : ∀ j, w j ≠ 0 → G.edge i j ∧ ⟪d, q j - q i⟫_ℝ < 0)
    (dep : (∑ j, w j • (q j - q i)) = 0) {k : I} (nz : w k ≠ 0) :
    ∃ u v, Weights G i u ∧ Weights G i v ∧ (∀ j, v j ≠ 0 → u j = 0) ∧
      rays q i u = rays q i v := by
  obtain ⟨a, ha⟩ := negative (d := d) (fun j e => (on j e).2) dep nz
  have rev : (∑ j, (-w j) • (q j - q i)) = 0 := by
    simp only [neg_smul, Finset.sum_neg_distrib, dep, neg_zero]
  obtain ⟨b, hb⟩ := negative (d := d) (w := fun j => -w j)
    (fun j e => (on j (neg_ne_zero.mp e)).2) rev (neg_ne_zero.mpr nz)
  have positive : 0 < w b := neg_neg_iff_pos.mp hb
  refine ⟨fun j => max (w j) 0, fun j => max (-w j) 0, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => le_max_right .., ?_, ⟨b, positive.trans_le (le_max_left ..)⟩⟩
    intro j ne
    exact (on j (fun e => ne (by simp [e]))).1
  · refine ⟨fun _ => le_max_right .., ?_, ⟨a, (neg_pos.mpr ha).trans_le (le_max_left ..)⟩⟩
    intro j ne
    exact (on j (fun e => ne (by simp [e]))).1
  · intro j ne
    apply max_eq_right
    by_contra! e
    exact ne (max_eq_right (neg_nonpos.mpr e.le))
  · rw [rays, rays, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [← sub_smul, halves, dep]

end Hull

theorem Spare.free (h : Spare G p r) (o : G.Obtuse p)
    (move : ∀ i, ‖q i - p i‖ ≤ r) : G.FreeStars q := by
  intro i d w on dep k
  by_contra nz
  obtain ⟨_, _, a, b, sep, same⟩ := Hull.mixed_dependence on dep nz
  exact Hull.separate h o move a b sep same

assert_kernel_only Hull.mixed_dependence
assert_kernel_only Spare.free
end
end TetraStereo.Combinatorics.Universal.Binary
