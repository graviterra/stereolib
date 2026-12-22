import TetraStereo.Replication.GraphTables

/-!
# Counting arbitrary gains at a lower scale

A positive lower bound on the gains of each row suffices to extract a
blocked matrix of minimum losses. The integer vector counts winning
positions. The right sides retain their actual gains after scaling.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

theorem lift_low {I J : Type*} [Fintype I] [Fintype J]
    (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (hlo : ∀ i j, 0 < g i j → a i ≤ g i j) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j:ℝ)) :
    ∃ (U : I → I → ℝ) (n : I → ℕ),
      (∀ i j, 0 ≤ U i j) ∧ (∀ i j, i ≠ j → Blocks (G.q i j) (U i j) (U j i)) ∧
      (∀ i, (∑ j, U i j * (n j:ℝ)) <
        ∑ j, (if 0 < g i j then g i j / a i * (w j:ℝ) else 0)) ∧
      (∀ i, n i = ∑ j, if 0 < g i j then w j else 0) ∧ (∑ i, n i) ≤ ∑ j, w j := by
  classical
  have wins (i : I) : (univ.filter fun j => 0 < g i j).Nonempty := by
    by_contra h
    have nonpos (j : J) : g i j ≤ 0 :=
      le_of_not_gt fun e => h ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    exact (hw i).not_ge (sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (nonpos j) (Nat.cast_nonneg _))
  have best (i k : I) : ∃ j, 0 < g k j ∧ ∀ b, 0 < g k b → g i b ≤ g i j := by
    obtain ⟨j,hj,m⟩ := exists_max_image _ (g i) (wins k)
    exact ⟨j,(mem_filter.mp hj).2,fun b hb => m b (mem_filter.mpr ⟨mem_univ _,hb⟩)⟩
  choose f pos high using best
  let U := fun i k => if i = k then (0:ℝ) else -g i (f i k) / a i
  have nn (i k) : 0 ≤ U i k := by
    unfold U
    split
    · exact le_rfl
    · rename_i e
      exact div_nonneg (neg_nonneg.mpr (le_of_not_gt fun h =>
        e (hg.single _ _ _ h (pos i k)))) (ha i).le
  have force (i k : I) (e : i ≠ k) (m n : ℕ)
      (h : g i (f k i) * m + g i (f i k) * n ≤ 0) : (m:ℝ) ≤ U i k*n := by
    simp only [U,if_neg e,div_mul_eq_mul_div]
    apply (le_div_iff₀ (ha i)).mpr
    linarith [mul_le_mul_of_nonneg_right (hlo i _ (pos k i)) (Nat.cast_nonneg (α := ℝ) m)]
  have blocked (i k : I) (e : i ≠ k) : Blocks (G.q i k) (U i k) (U k i) := by
    intro m n hm
    let v := fun j => (if j = f k i then m else 0) + (if j = f i k then n else 0)
    have z := hg.block i k e v (by simpa [v,sum_add_distrib] using hm)
    simp [v,mul_add,mul_ite,sum_add_distrib] at z
    exact z.imp (force i k e m n) (fun h => force k i e.symm n m (by rwa [add_comm]))
  let n := fun i => ∑ j, if 0 < g i j then w j else 0
  have cost : (∑ i, n i) ≤ ∑ j, w j := by
    unfold n
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    by_cases h : ∃ k, 0 < g k j
    · obtain ⟨k,hk⟩ := h
      rw [sum_eq_single k, if_pos hk]
      · intro i _ e
        exact if_neg (fun hi => e (hg.single _ _ _ hi hk))
      · simp
    push Not at h
    simp [not_lt.mpr (h _)]
  refine ⟨U,n,nn,blocked,fun i => ?_,fun _ => rfl,cost⟩
  have hp : 0 < ∑ j, g i j / a i * (w j:ℝ) := by
    simp only [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_pos (hw i) (inv_pos.mpr (ha i))
  refine lt_of_lt_of_le (lt_add_of_pos_right _ hp) ?_
  simp only [n,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,mul_sum]
  rw [sum_comm (s := (univ : Finset I)), ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases h : ∃ k, 0 < g k j
  · obtain ⟨k,hk⟩ := h
    rw [sum_eq_single k, if_pos hk]
    · by_cases e : i = k
      · subst k
        simp [U,hk]
      have ne : ¬ 0 < g i j := fun t => e (hg.single _ _ _ t hk)
      rw [if_neg ne, ← add_mul]
      apply mul_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
      rw [show U i k = -g i (f i k) / a i from if_neg e, ← add_div]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [high i k j hk]) (ha i).le
    · intro b _ e
      rw [if_neg (show ¬0 < g b j from fun t => e (hg.single _ _ _ t hk)),mul_zero]
    · simp
  push Not at h
  simp only [if_neg (not_lt.mpr (h _)),mul_zero,sum_const_zero,zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (h i) (ha i).le) (Nat.cast_nonneg _)

#print axioms lift_low
end Replication.GraphMargin
