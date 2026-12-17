import TetraStereo.Combinatorics.FourLawQRows

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Select
variable {n : ℕ} [NeZero n] {x y : ZMod n → Bool}

variable {k : ℕ} {a b c d : Dir n} {f g : Signal n}

structure Tie6 (x y : ZMod n → Bool) : Prop where
  same : wt x = wt y
  ub : wt x ≠ wt (flip x)
  eq : scans 6 x = scans 6 y

theorem six_sum (t : Tie6 x y) (a : Test k f) (h : k ≤ 6) :
    ∑ d, f d x = ∑ d, f d y := by
  apply Spacing.oriented (by decide) t.same t.ub t.eq
    ((Order.sum' _ (f := f) a.cost).raise h)
  intro i u w
  simp_rw [a.move]
  exact Equiv.sum_comp (Equiv.mulRight u) (fun d => f d w)


/-- The selector is even in the direction. Each value is counted at least
twice, so total squared mass two bounds it by one. A cubic test suffices. -/
theorem transfer_six (hn : 3 ≤ n) (t : Tie6 x y) (cost : Test 2 f)
    (symm : ∀ i, f (-i) y = f i y) (s : Picks f x a b) :
    ∃ c d, Picks f y c d := by
  classical
  have mass : ∑ i, f i y * f i y = 2 := by
    rw [← six_sum t (cost.mul cost) (by decide),picked_sum s (fun i => f i x)]
    have ne := s.1
    simp [s.2,ne,ne.symm,one_add_one_eq_two]
  have bound (i : Dir n) : f i y ≤ 1 := by
    have le := sum_le_sum_of_subset_of_nonneg (s := {i,-i}) (t := univ)
      (f := fun j => f j y * f j y) (subset_univ _)
      (fun j _ _ => mul_self_nonneg _)
    rw [sum_pair (opposite hn i).symm,symm,mass] at le
    nlinarith
  have z : ∑ i, f i y * f i y * (1 - f i y) = 0 := by
    rw [← six_sum t ((cost.mul cost).mul ((fixed 1).sub cost)) le_rfl]
    refine sum_eq_zero fun i _ => ?_
    rw [s.2]
    split_ifs <;> norm_num1
    exact False.elim (s.1 (by grind))
  have bit (i) : f i y = 0 ∨ f i y = 1 := by
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (mul_self_nonneg (f j y))
      (sub_nonneg.mpr (bound j)))).mp z i (mem_univ _)
    simpa [mul_eq_zero,sub_eq_zero,eq_comm (a := (1:ℝ))] using e
  let T := univ.filter (fun i => f i y = 1)
  have form (i) : f i y = if i ∈ T then 1 else 0 := by
    rcases bit i with e|e <;> simp [T,e]
  have size : (T.card : ℝ) = 2 := by
    have e := six_sum t cost (by decide)
    have j := picked_sum s (fun _ => 1)
    rw [← show ∑ i, f i y = (T.card : ℝ) by
      simp_rw [form]
      rw [← sum_filter];simp [T],← e]
    simpa [one_add_one_eq_two] using j
  obtain ⟨c,d,hcd,ht⟩ := card_eq_two.mp (show T.card = 2 by exact_mod_cast size)
  refine ⟨c,d,hcd,fun i => ?_⟩
  rw [form,ht]
  by_cases hc : i = c
  · simp [hc,hcd]
  simp [hc]


assert_kernel_only transfer_six

end Select
end Spectral

end Law

end
end TetraStereo.Four
