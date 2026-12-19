import TetraStereo.Combinatorics.UniversalSpinMoments

/-!
# Positive polynomials for the bottom of a finite spectrum

For offsets `x i = E - λ i`, each negative offset supplies a factor
`1 + X / (-x i)`. Skip all zero offsets, so a degenerate minimum needs
no choice of a distinguished ground state.
-/

namespace TetraStereo.Combinatorics.SpinReturn.Positive
open Polynomial

private theorem on_set {d : ℕ} (x : Fin d → ℝ) (hn : ∀ i, x i ≤ 0)
    (s : Finset (Fin d)) (ne : ∀ i ∈ s, x i ≠ 0) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ s.card ∧ p.coeff 0 = 1 ∧
      (∀ i, 0 ≤ p.coeff i) ∧ ∀ i ∈ s, p.eval (x i) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, by simp, by simp, ?_, by simp⟩
    intro i
    by_cases hi : i = 0 <;> simp [coeff_one, hi]
  | @insert i s hi ih =>
    obtain ⟨p, deg, h0, hp, roots⟩ := ih (fun j hj => ne j (Finset.mem_insert_of_mem hj))
    have xi := ne i (Finset.mem_insert_self i s)
    have weight : 0 ≤ -(x i)⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr (hn i))
    refine ⟨p + C (-(x i)⁻¹) * (X * p), ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      refine natDegree_add_le_of_degree_le (Nat.le_succ_of_le deg)
        ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_))
      rw [natDegree_X, Nat.add_comm 1]
      exact Nat.add_le_add_right deg 1
    · rw [coeff_add, h0]
      simp [coeff_zero_eq_eval_zero]
    · intro j
      rw [coeff_add, coeff_C_mul]
      refine add_nonneg (hp j) (mul_nonneg weight ?_)
      cases j with
      | zero => simp [coeff_zero_eq_eval_zero]
      | succ k => rw [coeff_X_mul]; exact hp k
    · intro j hj
      rw [eval_add, eval_mul, eval_C, eval_mul, eval_X]
      rcases Finset.mem_insert.mp hj with rfl | h
      · rw [← mul_assoc, neg_mul, inv_mul_cancel₀ xi, neg_one_mul, add_neg_cancel]
      · simp [roots j h]

theorem build {d : ℕ} (x : Fin d → ℝ) (hn : ∀ i, x i ≤ 0) (hz : ∃ i, x i = 0) :
    ∃ p : Polynomial ℝ, p.natDegree < d ∧ p.coeff 0 = 1 ∧
      (∀ i, 0 ≤ p.coeff i) ∧ ∀ i, x i ≠ 0 → p.eval (x i) = 0 := by
  classical
  let s := Finset.univ.filter (fun i => x i ≠ 0)
  have mem (i : Fin d) : i ∈ s ↔ x i ≠ 0 := by simp [s]
  obtain ⟨j, hj⟩ := hz
  have lt : s.card < d := by
    have proper : s ⊂ Finset.univ :=
      ⟨Finset.subset_univ _, fun h => (mem j).mp (h (Finset.mem_univ j)) hj⟩
    simpa using Finset.card_lt_card proper
  obtain ⟨p, deg, h0, hp, roots⟩ := on_set x hn s fun i => (mem i).mp
  exact ⟨p, deg.trans_lt lt, h0, hp, fun i hi => roots i ((mem i).mpr hi)⟩

theorem positive (p : Polynomial ℝ) (h0 : p.coeff 0 = 1) (hp : ∀ i, 0 ≤ p.coeff i)
    {x : ℝ} (hx : 0 < x) : 0 < p.eval x := by
  rw [eval_eq_sum_range]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i) (pow_nonneg hx.le i))
    ⟨0, by simp, by simp [h0]⟩

assert_kernel_only build
assert_kernel_only positive

end TetraStereo.Combinatorics.SpinReturn.Positive
