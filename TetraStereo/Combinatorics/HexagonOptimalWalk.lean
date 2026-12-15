import TetraStereo.Combinatorics.HexagonOptimalPlan

/-!
# The alternating walk has the exact endpoint identities

Two consecutive unit steps on the central projection level have a
prescribed sum. This enforces repetition after two steps and fixes the
step returning from either terminal bend.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

open scoped InnerProductSpace

namespace StrictWalk

open Four

variable {L : ℕ} {w : ℕ → Bool}

private theorem central_sum {p q : V} (hp : ‖p‖^2 = 1) (hq : ‖q‖^2 = 1)
    (hnp : ⟪n,p⟫_ℝ = 1) (hnq : ⟪n,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 1/3) :
    p+q = (4/3:ℝ) • n := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, mul_pow,
    real_inner_smul_right, real_inner_comm n, inner_add_right, hnp, hnq, hp, hq,
    hpq, n_sq, Real.norm_eq_abs, sq_abs]
  norm_num

private theorem end_data {b p q v g : V}
    (hb : ‖b‖^2 = 1) (hp : ‖p‖^2 = 1) (hq : ‖q‖^2 = 1) (hv : ‖v‖^2 = 1)
    (hbp : ⟪b,p⟫_ℝ = 1/3) (hpq : ⟪p,q⟫_ℝ = 1/3) (hqv : ⟪q,v⟫_ℝ = 1/3)
    (hnp : ⟪n,p⟫_ℝ = 1) (hnq : ⟪n,q⟫_ℝ = 1) (hnv : ⟪n,v⟫_ℝ = 1)
    (hnb : ⟪n,b⟫_ℝ = 1 ∨ ⟪n,b⟫_ℝ = -1/3) (hg : g = virtualStep b p) :
    ⟪n,b⟫_ℝ = 1 ∨ (⟪n,b⟫_ℝ = -1/3 ∧ ⟪n,g⟫_ℝ = -11/9 ∧
      b+q = (2/3:ℝ) • p ∧ v = p) := by
  rcases hnb with h|h
  · exact Or.inl h
  refine Or.inr ⟨h, ?_, ?_, ?_⟩
  · rw [hg, virtualStep, if_neg (show ⟪n,b⟫_ℝ ≠ 1 by rw [h]; norm_num),
      inner_sub_right, real_inner_smul_right, h, hnp]
    norm_num
  · have hsum := central_sum hp hq hnp hnq hpq
    have hbq := congrArg (fun x : V => ⟪b,x⟫_ℝ) hsum
    dsimp only at hbq
    rw [inner_add_right, real_inner_smul_right, real_inner_comm n b, hbp, h] at hbq
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, mul_pow,
      real_inner_smul_right, inner_add_left, real_inner_comm p q,
      hpq, hbp, hb, hp, hq, Real.norm_eq_abs, sq_abs]
    linarith only [hbq]
  · apply add_left_cancel (a := q)
    rw [central_sum hq hv hnq hnv hqv, add_comm q p, central_sum hp hq hnp hnq hpq]

private theorem physical (w : ℕ → Bool) {i : ℕ} (hi : 1 ≤ i) (hf : i ≤ L) :
    walk L w i = actual L w i := by
  rw [walk, if_neg (by omega), if_neg (by omega)]

private theorem two_levels (w : ℕ → Bool) {i : ℕ} (hi : 1 ≤ i) (hf : i ≤ L) :
    ⟪n,walk L w i⟫_ℝ = 1 ∨ ⟪n,walk L w i⟫_ℝ = -1/3 := by
  rw [physical w hi hf, actual, n, real_inner_smul_left, inner_add_left,
    dot 1 (by decide) _ (code_lt L w i), dot 2 (by decide) _ (code_lt L w i)]
  have b := code_lt L w i
  generalize code L w i = c at *
  interval_cases c <;> norm_num

theorem optimal (hL : 5 ≤ L) (h : ∀ i, 1 ≤ i → i+4 ≤ L → w i ≠ w (i+1)) :
    OptimalPlan L (path (walk L w)) (walk L w) t n := by
  have hp := plan hL h
  refine ⟨hp, ?_, ?_⟩
  · apply end_data (hp.unit 1 (by omega)) (hp.unit 2 (by omega)) (hp.unit 3 (by omega))
      (hp.unit 4 (by omega)) (hp.adj 1 (by omega)) (hp.adj 2 (by omega)) (hp.adj 3 (by omega))
      (hp.center 2 (by omega) (by omega)) (hp.center 3 (by omega) (by omega))
      (hp.center 4 (by omega) (by omega)) (two_levels w le_rfl (by omega))
    rw [physical w (i:=1) le_rfl (by omega), physical w (i:=2) (by omega) (by omega)]
    simp [walk]
  · have prev (i j : ℕ) (hij : i+1 = j) (hi : i ≤ L) :
        ⟪walk L w j, walk L w i⟫_ℝ = 1/3 := by
      rw [← hij, real_inner_comm]
      exact hp.adj i hi
    apply end_data (hp.unit L (by omega)) (hp.unit (L-1) (by omega))
      (hp.unit (L-2) (by omega)) (hp.unit (L-3) (by omega))
      (prev (L-1) L (by omega) (by omega)) (prev (L-2) (L-1) (by omega) (by omega))
      (prev (L-3) (L-2) (by omega) (by omega))
      (hp.center (L-1) (by omega) (by omega)) (hp.center (L-2) (by omega) (by omega))
      (hp.center (L-3) (by omega) (by omega)) (two_levels w (by omega) le_rfl)
    rw [physical w (i:=L) (by omega) le_rfl, physical w (i:=L-1) (by omega) (by omega)]
    simp [walk]

end StrictWalk

theorem optimal_plan {L : ℕ} {w : ℕ → Bool} (hL : 5 ≤ L)
    (h : ∀ i, 1 ≤ i → i+4 ≤ L → w i ≠ w (i+1)) :
    ∃ y u t n, OptimalPlan L y u t n ∧
      Ideal L (fun i => y i + t) (fun i => y i + (1/2:ℝ) • (u i - u (i+1)))
        (fun i => y i - t) ∧
      ∀ i, i+2 ≤ L →
        hand (fun j => y j + t) (fun j => y j + (1/2:ℝ) • (u j - u (j+1))) i = w i := by
  have hp := StrictWalk.optimal hL h
  exact ⟨_, _, _, _, hp, hp.toStrictPlan.ideal, StrictWalk.walk_hand hL h⟩

assert_kernel_only StrictWalk.optimal
assert_kernel_only optimal_plan

end

end TetraStereo.Combinatorics.HexagonStrip
