import TetraStereo.Combinatorics.UniversalHingeFive

/-!
# Minimum total squared separation in a dimension-deficient configuration

For n sites, centering the indicator of any pair gives squared norm
2(n−2)/n. A balanced vector thus has each off-diagonal product bounded by
(n−2)/(2n) times its total squared weight. Applying that inequality only
to excesses above the common minimum gives the ordered-sum lower bound.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Five
open Finset HexagonStrip
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pair_product (w : I → ℝ) (hz : ∑ i, w i = 0) (i j : I) (ne : i ≠ j) :
    2*(Fintype.card I : ℝ)*(w i * w j) ≤ ((Fintype.card I : ℝ)-2) * ∑ k, w k^2 := by
  classical
  let n : ℝ := Fintype.card I
  have np : 0 < n := by
    unfold n
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩)
  let a (k : I) : ℝ := (if i = k then 1 else 0) + (if j = k then 1 else 0)
  have d : ∑ k, (n*a k - 2) * w k = n*(w i + w j) := by
    simp [a,sub_mul,mul_assoc,add_mul,ite_mul,sum_sub_distrib,sum_add_distrib,← mul_sum,hz]
  have v : ∑ k, (n*a k - 2)^2 = 2*n*(n-2) := by
    have s : ∑ k, a k = 2 := by simp [a,sum_add_distrib]; norm_num
    have sqr (k : I) : a k ^ 2 = a k := by
      by_cases t : i = k
      · subst k; simp [a,ne.symm]
      by_cases u : j = k <;> simp [a,t,u]
    simp only [sub_sq,mul_pow,sqr,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,s,
      sum_const,card_univ,nsmul_eq_mul]
    unfold n
    ring
  have h := sum_mul_sq_le_sq_mul_sq univ (fun k => n*a k - 2) w
  rw [d,v] at h
  apply le_of_mul_le_mul_left _ np
  change n * (2*n*(w i * w j)) ≤ n * ((n-2) * ∑ k, w k^2)
  linarith only [sq_nonneg (n*(w i - w j)),h]

theorem dependent_sum {l : ℝ} (x : I → E) (dep : ¬ AffineIndependent ℝ x)
    (hn : 3 ≤ Fintype.card I) (bounds : ∀ i j, i ≠ j → l ≤ ‖x i-x j‖^2) :
    let n : ℝ := Fintype.card I
    (n*(n-1) + 2*n/(n-2))*l ≤ ∑ i, ∑ j, ‖x i-x j‖^2 := by
  classical
  intro n
  have np : 0 < n-2 := by
    have g : (3:ℝ) ≤ n := by unfold n; exact_mod_cast hn
    linarith
  rw [← Flip.pd_sq_dist_iff,Flip.PD] at dep
  push Not at dep
  obtain ⟨w,hz,ne,h⟩ := dep
  let q := ∑ k, w k ^ 2
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have pos : 0 < q := sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  have pair (i j : I) :
      2*n*(w i*w j*‖x i-x j‖^2) ≤
        2*n*(w i*w j*l) + (n-2)*q*(‖x i-x j‖^2-l) +
          if i = j then (n-2)*q*l - 2*n*(w i^2*l) else 0 := by
    by_cases e : i = j
    · rw [e,if_pos rfl,sub_self,norm_zero]
      exact le_of_eq (by ring)
    rw [if_neg e,add_zero]
    have g := mul_le_mul_of_nonneg_right (pair_product w hz i j e) (sub_nonneg.mpr (bounds i j e))
    change 2*n*(w i*w j)*(‖x i-x j‖^2-l) ≤ (n-2)*q*(‖x i-x j‖^2-l) at g
    linarith only [g]
  have e := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => pair i j))
  simp only [sum_ite_eq,mem_univ,ite_true,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
    hz,sum_const,card_univ,nsmul_eq_mul] at e
  unfold Flip.form at h
  have b := mul_le_mul_of_nonneg_left h (show 0 ≤ n from by linarith)
  rw [← mul_div_cancel_right₀ (n*(n-1)) np.ne',← add_div,mul_comm _ l,← mul_div_assoc,
    div_le_iff₀ np]
  apply le_of_mul_le_mul_right _ pos
  unfold q n at e ⊢
  unfold n at b
  linarith only [e,b]

theorem sum_lower {l : ℝ} (x : Fin 5 → V)
    (bounds : ∀ i j, i ≠ j → l ≤ ‖x i-x j‖^2) :
    70/3*l ≤ ∑ i, ∑ j, ‖x i-x j‖^2 := by
  have dep : ¬ AffineIndependent ℝ x := by
    intro h
    have g := h.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range x))) 1)
    norm_num [V,finrank_euclideanSpace] at g
  have b := dependent_sum x dep (by simp) bounds
  norm_num at b
  linarith

assert_kernel_only pair_product
assert_kernel_only dependent_sum
assert_kernel_only sum_lower
end TetraStereo.Combinatorics.Universal.Hinge.Five
