import TetraStereo.Combinatorics.UniversalPackingStressLocal

/-!
# Every failed open-hemisphere test has a mixed witness on at most four rays

A larger support can be reduced to any four of its indices, with new
coefficients, by dimension in three-space. The same half-space then
forces both signs in the new relation. The placement need not be
injective, and the selected support need not be minimal.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonStrip Packing
open scoped InnerProductSpace

variable {I : Type} [Fintype I]

private theorem four_rays (v : I → V) (s : Finset I) (hs : s.card = 4) :
    ∃ w : I → ℝ, (∀ j, w j ≠ 0 → j ∈ s) ∧
      (∑ j, w j • v j) = 0 ∧ ∃ j, w j ≠ 0 := by
  classical
  have dep : ¬ LinearIndepOn ℝ v (s : Set I) := by
    intro ind
    have u : LinearIndependent ℝ (fun j : s => v j.val) := ind
    have small : s.card ≤ 3 := by
      simpa [V, finrank_euclideanSpace] using u.fintype_card_le_finrank
    omega
  rw [linearIndepOn_finset_iff] at dep
  push Not at dep
  obtain ⟨u, zero, k, hk, nz⟩ := dep
  let w (j : I) := if j ∈ s then u j else 0
  refine ⟨w, ?_, ?_, k, by simpa [w, hk] using nz⟩
  · intro j ne
    by_contra no
    exact ne (if_neg no)
  rw [← Finset.sum_subset (Finset.subset_univ s)
    (fun j _ h => by simp [w, h])]
  exact (Finset.sum_congr rfl (fun j h => by simp [w, h])).trans zero

private theorem some_positive {v : I → V} {d : V} {w : I → ℝ}
    (side : ∀ j, w j ≠ 0 → ⟪d, v j⟫_ℝ < 0)
    (eq : (∑ j, w j • v j) = 0) {k : I} (nz : w k ≠ 0) : ∃ j, 0 < w j := by
  by_contra! nonpos
  have e := congrArg (fun x => ⟪d, x⟫_ℝ) eq
  simp only [inner_sum, real_inner_smul_right, inner_zero_right] at e
  have nn (j : I) : 0 ≤ w j * ⟪d, v j⟫_ℝ := by
    by_cases h : w j = 0
    · simp [h]
    exact mul_nonneg_of_nonpos_of_nonpos (nonpos j) (side j h).le
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp e k (Finset.mem_univ k)
  exact (mul_ne_zero nz (side k nz).ne) z

theorem small_side {G : Net I} {p : I → V} (bad : ¬ G.FreeStars p) :
    ∃ (i : I) (w : I → ℝ) (s : Finset I) (d : V), s.card ≤ 4 ∧
      (∀ j, w j ≠ 0 → j ∈ s ∧ G.edge i j ∧ ⟪d,p j-p i⟫_ℝ < 0) ∧
      (∃ j, 0 < w j) ∧ (∃ j, w j < 0) ∧ (∑ j, w j • (p j-p i)) = 0 := by
  classical
  unfold Net.FreeStars at bad
  push Not at bad
  obtain ⟨i, d, u, side, eq, k, nz⟩ := bad
  let t := Finset.univ.filter (fun j => u j ≠ 0)
  have small : ∃ (w : I → ℝ) (s : Finset I), s.card ≤ 4 ∧ s ⊆ t ∧
      (∀ j, w j ≠ 0 → j ∈ s) ∧ (∑ j, w j • (p j-p i)) = 0 ∧ ∃ j, w j ≠ 0 := by
    rcases le_total t.card 4 with h | h
    · exact ⟨u,t,h,Finset.Subset.refl _,fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩,eq,k,nz⟩
    obtain ⟨s, sub, hs⟩ := Finset.exists_subset_card_eq h
    obtain ⟨w, on, zero, nonzero⟩ := four_rays (fun j => p j-p i) s hs
    exact ⟨w,s,hs.le,sub,on,zero,nonzero⟩
  obtain ⟨w, s, card, sub, on, zero, l, wl⟩ := small
  have inner (j : I) (ne : w j ≠ 0) := side j (Finset.mem_filter.mp (sub (on j ne))).2
  refine ⟨i,w,s,d,card,fun j ne => ⟨on j ne,inner j ne⟩,
    some_positive (d := d) (fun j ne => (inner j ne).2) zero wl,?_,zero⟩
  have rev : (∑ j, (-w j) • (p j-p i)) = 0 := by
    simp only [neg_smul, Finset.sum_neg_distrib, zero, neg_zero]
  obtain ⟨j,hj⟩ := some_positive (d := d) (w := fun j => -w j)
    (fun j ne => (inner j (neg_ne_zero.mp ne)).2) rev (neg_ne_zero.mpr wl)
  exact ⟨j, neg_pos.mp hj⟩

theorem small_circuit {G : Net I} {p : I → V} (bad : ¬ G.FreeStars p) :
    ∃ (i : I) (w : I → ℝ) (s : Finset I), s.card ≤ 4 ∧
      (∀ j, w j ≠ 0 → j ∈ s ∧ G.edge i j) ∧ (∃ j, 0 < w j) ∧ (∃ j, w j < 0) ∧
      (∑ j, w j • (p j-p i)) = 0 := by
  obtain ⟨i,w,s,_,card,on,pos,neg,zero⟩ := small_side bad
  exact ⟨i,w,s,card,fun j ne => ⟨(on j ne).1,(on j ne).2.1⟩,pos,neg,zero⟩

assert_kernel_only small_side
assert_kernel_only small_circuit
end TetraStereo.Combinatorics.Universal.Binary
