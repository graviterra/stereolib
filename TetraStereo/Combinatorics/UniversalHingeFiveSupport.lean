import TetraStereo.Combinatorics.UniversalHingeFiveBalance

/-!
# Equality forces a split with two sites on one side and three on the other

The squared residual from the centered signs is a multiple of one
minus the squared sign sum. At equality it must vanish. This fixes all
weight ratios and rules out zero weights.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Five
open Finset

theorem tight_support (w : Fin 5 → ℝ) (hz : ∑ i, w i = 0) (ne : w ≠ 0)
    (tight : 5*(∑ i, |w i|)^2 = 24*∑ i, w i^2) :
    ∃ P : Finset (Fin 5), P.card = 2 ∧
      ∀ i j, (0 < w i*w j ↔ (i ∈ P ↔ j ∈ P)) ∧ w i ≠ 0 := by
  let P := univ.filter (fun i => 0 ≤ w i)
  let s (i : Fin 5) : ℝ := 2*(if i ∈ P then 1 else 0) - 1
  let t := ∑ i, s i
  let a := ∑ i, |w i|
  let b (i : Fin 5) := 5*s i - t
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have pos : 0 < a := sum_pos' (fun j _ => abs_nonneg _) ⟨i,mem_univ _,abs_pos.mpr hi⟩
  have tval : t = 2*(P.card : ℝ) - 5 := by simp [t,s,sum_sub_distrib,mul_comm]
  have s2 (i : Fin 5) : s i ^ 2 = 1 := by
    by_cases h : i ∈ P <;> norm_num [s,h]
  have dot (i : Fin 5) : s i * w i = |w i| := by
    by_cases h : 0 ≤ w i
    · norm_num [s,P,h,abs_of_nonneg h]
    norm_num [s,P,h,abs_of_neg (lt_of_not_ge h)]
  have dot' : ∑ i, b i * w i = 5*a := by
    simp only [b,sub_mul,mul_assoc,dot,sum_sub_distrib,← mul_sum,hz,mul_zero,sub_zero,a]
  have var : ∑ i, b i ^ 2 = 125-5*t^2 := by
    simp only [b,sub_sq,mul_pow,s2,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold t
    norm_num
    ring
  have resid : ∑ i, (a*b i - 24*w i)^2 = 5*(1-t^2)*a^2 := by
    have cross (i : Fin 5) : 2*(a*b i)*(24*w i) = 48*a*(b i*w i) := by ring
    simp only [sub_sq,cross,mul_pow,sum_add_distrib,sum_sub_distrib,← mul_sum,var,dot']
    change 5*a^2 = _ at tight
    linarith only [tight]
  have tp : 1 ≤ t^2 := by
    rw [tval]
    rcases (show P.card ≤ 2 ∨ 3 ≤ P.card by omega) with h|h
    · have k : (P.card : ℝ) ≤ 2 := by exact_mod_cast h
      nlinarith
    have k : (3:ℝ) ≤ P.card := by exact_mod_cast h
    nlinarith
  have tn : 0 ≤ 5*(1-t^2)*a^2 := resid ▸ sum_nonneg (fun i _ => sq_nonneg _)
  have te : t^2 = 1 := by
    have f := nonneg_of_mul_nonneg_left tn (sq_pos_of_pos pos)
    linarith
  rw [te,sub_self,mul_zero,zero_mul] at resid
  have nz (i : Fin 5) : w i ≠ 0 := by
    intro zero
    have eq := sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp
      resid i (mem_univ _))
    rw [zero,mul_zero,sub_zero] at eq
    have u : 5*s i - t = 0 := (mul_eq_zero.mp eq).resolve_left pos.ne'
    rw [← sub_eq_zero.mp u,mul_pow,s2] at te
    norm_num at te
  have same (i j : Fin 5) : 0 < w i*w j ↔ (i ∈ P ↔ j ∈ P) := by
    simp only [P,mem_filter,mem_univ,true_and]
    rcases lt_or_gt_of_ne (nz i) with l|l <;> rcases lt_or_gt_of_ne (nz j) with r|r
    · simp [mul_pos_of_neg_of_neg l r,not_le.mpr l,not_le.mpr r]
    · simp [not_lt.mpr (mul_neg_of_neg_of_pos l r).le,not_le.mpr l,r.le]
    · simp [not_lt.mpr (mul_neg_of_pos_of_neg l r).le,l.le,not_le.mpr r]
    simp [mul_pos l r,l.le,r.le]
  have count : P.card = 2 ∨ P.card = 3 := by
    have v : (t-1)*(t+1) = 0 := by linarith
    rcases mul_eq_zero.mp v with h|h
    · right; exact_mod_cast (show (P.card : ℝ) = 3 by linarith)
    left; exact_mod_cast (show (P.card : ℝ) = 2 by linarith)
  rcases count with h|h
  · exact ⟨P,h,fun i j => ⟨same i j,nz i⟩⟩
  exact ⟨Pᶜ,by simp [card_compl,h],fun i j => ⟨by simp [same i j]; tauto,nz i⟩⟩

assert_kernel_only tight_support
end TetraStereo.Combinatorics.Universal.Hinge.Five
