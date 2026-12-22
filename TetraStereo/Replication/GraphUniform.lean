import TetraStereo.Replication.GraphTables

/-!
# Keeping integer lengths in the graph reduction

For unit positive gains, independent minimization of the loss on each
ordered pair only increases the totals. The number of winning slots for
each vertex is unchanged when replacing the resulting losses by graph cells.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Scale all strict inequalities by a common factor to use the
unit-slack refinement, then cancel the scale on the same vector. -/
private theorem refine_strict (G : Graph I) (U : I → I → ℝ) (x : I → ℝ)
    (hn : ∀ i j, 0 ≤ U i j) (hx : 0 ≤ x)
    (hs : ∀ i, (∑ j, U i j * x j) < x i)
    (hb : ∀ i j, i ≠ j → Blocks (G.q i j) (U i j) (U j i)) :
    ∃ L, Form G L ∧ ∀ i, (∑ j, L i j * x j) < x i := by
  let d := fun i => x i - ∑ j, U i j * x j
  have hd (i : I) : 0 < d i := sub_pos.mpr (hs i)
  let c := 1 + ∑ i, (d i)⁻¹
  have nn (i : I) : 0 ≤ (d i)⁻¹ := (inv_pos.mpr (hd i)).le
  have hc : 0 < c := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => nn i)
  have scale (A : I → I → ℝ) (i : I) :
      step A (fun j => c * x j) i = 1 + c * ∑ j, A i j * x j := by
    simp only [step,mul_sum,mul_left_comm c]
  have s : step U (fun j => c * x j) ≤ fun j => c * x j := by
    intro i
    have hi : (d i)⁻¹ ≤ c :=
      (single_le_sum (f := fun j => (d j)⁻¹) (fun j _ => nn j) (mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    have ge := mul_le_mul_of_nonneg_right hi (hd i).le
    rw [inv_mul_cancel₀ (hd i).ne'] at ge
    rw [scale]
    unfold d at ge
    linarith
  obtain ⟨L,hL,le⟩ := refine_table G U _ hn s (fun i => mul_nonneg hc.le (hx i)) hb
  refine ⟨L,hL,fun i => ?_⟩
  have h := le i
  rw [scale] at h
  exact lt_of_mul_lt_mul_left (by linarith : c * (∑ j, L i j * x j) < c * x i) hc.le

/-- Uniform positive gains permit replacement by one probe per vertex
without increasing the length of a strict integer win. -/
theorem uniform_reduce (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (unit : ∀ i j, 0 < g i j → g i j = 1) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j:ℝ)) :
    ∃ (L : I → I → ℝ) (n : I → ℕ), Form G L ∧
      (∀ i, (∑ j, L i j * (n j:ℝ)) < n i) ∧ (∑ i, n i) ≤ ∑ j, w j := by
  classical
  have wins (i : I) : (univ.filter fun j => 0 < g i j).Nonempty := by
    by_contra h
    have nonpos (j : J) : g i j ≤ 0 :=
      le_of_not_gt fun e => h ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    exact (hw i).not_ge (sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (nonpos j) (Nat.cast_nonneg _))
  have best (i k : I) : ∃ j, 0 < g k j ∧ ∀ a, 0 < g k a → g i a ≤ g i j := by
    obtain ⟨j,hj,m⟩ := exists_max_image _ (g i) (wins k)
    exact ⟨j,(mem_filter.mp hj).2,fun a ha => m a (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩
  choose f pos high using best
  let U := fun i k => (if i = k then 1 else 0) - g i (f i k)
  have nn (i k) : 0 ≤ U i k := by
    apply sub_nonneg.mpr
    split
    · exact hg.cap _ _
    · rename_i e
      exact le_of_not_gt fun h => e (hg.single _ _ _ h (pos i k))
  have blocked (i k : I) (e : i ≠ k) : Blocks (G.q i k) (U i k) (U k i) := by
    intro m n hm
    let v := fun j => (if j = f k i then m else 0) + (if j = f i k then n else 0)
    have z := hg.block i k e v (by simpa [v,sum_add_distrib] using hm)
    simp [v,mul_add,mul_ite,sum_add_distrib,unit _ _ (pos k i),unit _ _ (pos i k)] at z
    simp only [U,if_neg e,if_neg e.symm]
    rcases z with a | a
    · left; linarith
    · right; linarith
  let n := fun i => ∑ a, if 0 < g i a then w a else 0
  have cost : (∑ i, n i) ≤ ∑ a, w a := by
    unfold n
    rw [sum_comm]
    apply sum_le_sum
    intro a _
    by_cases h : ∃ k, 0 < g k a
    · obtain ⟨k,hk⟩ := h
      rw [sum_eq_single k, if_pos hk]
      · intro i _ e
        exact if_neg (fun hi => e (hg.single _ _ _ hi hk))
      · simp
    push Not at h
    simp [not_lt.mpr (h _)]
  have strict (i : I) : (∑ k, U i k * (n k:ℝ)) < n i := by
    rw [← sub_pos, ← gains_sum U (fun k => (n k:ℝ))]
    refine (hw i).trans_le ?_
    simp only [n,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,mul_sum]
    rw [sum_comm (s := (univ : Finset I))]
    apply sum_le_sum
    intro a _
    by_cases h : ∃ k, 0 < g k a
    · obtain ⟨k,hk⟩ := h
      rw [sum_eq_single k, if_pos hk]
      · have eq : gains U i k = g i (f i k) := by simp [gains,U]
        rw [eq]
        exact mul_le_mul_of_nonneg_right (high i k a hk) (Nat.cast_nonneg _)
      · intro j _ e
        rw [if_neg (show ¬0 < g j a from fun hj => e (hg.single _ _ _ hj hk)),mul_zero]
      · simp
    push Not at h
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg (h i) (Nat.cast_nonneg _))
    exact sum_nonneg fun k _ => by rw [if_neg (not_lt.mpr (h k)),mul_zero]
  obtain ⟨L,hL,hs⟩ := refine_strict G U (fun k => (n k:ℝ)) nn (fun _ => Nat.cast_nonneg _)
    strict blocked
  exact ⟨L,n,hL,hs,cost⟩

#print axioms uniform_reduce
end Replication.GraphMargin
