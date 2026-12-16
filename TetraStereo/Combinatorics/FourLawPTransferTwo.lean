import TetraStereo.Combinatorics.FourLawPSelect

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

namespace Select
variable {x y : ZMod n → Bool} {k l : ℕ}

variable {a b c d : (ZMod n)ˣ} {f g : Signal n}

def Picks (f : Signal n) (x : ZMod n → Bool) (a b : (ZMod n)ˣ) :=
  a ≠ b ∧ ∀ i, f i x = (if i = a then 1 else 0) + (if i = b then 1 else 0)

theorem picked_sum (s : Picks f x a b) (r : (ZMod n)ˣ → ℝ) :
    ∑ i, f i x * r i = r a + r b := by
  simp [s.2,add_mul,ite_mul,sum_add_distrib]

/-- The selector need only be certified on the reference word.
A fourth moment forces it to be binary on any rival. -/
theorem transfer (t : Tie8 x y) (cost : Test 2 f) (s : Picks f x a b) :
    ∃ c d, Picks f y c d := by
  classical
  have w := cost.mul (cost.sub (fixed 1))
  have h := total t (w.mul w) le_rfl
  have z : ∑ i, (f i y * (f i y - 1)) * (f i y * (f i y - 1)) = 0 := by
    rw [← h]
    refine sum_eq_zero fun i _ => ?_
    rw [s.2]
    split_ifs <;> norm_num1
    exact False.elim (s.1 (by grind))
  have bit (i) : f i y = 0 ∨ f i y = 1 := by
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_self_nonneg (f j y * (f j y - 1)))).mp z i (mem_univ _)
    simpa [mul_eq_zero,sub_eq_zero] using e
  let T := univ.filter (fun i => f i y = 1)
  have form (i) : f i y = if i ∈ T then 1 else 0 := by
    rcases bit i with e|e <;> simp [T,e]
  have size : (T.card : ℝ) = 2 := by
    have e := total t cost (by decide)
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

theorem selected (t : Tie8 x y) (cost : Test 2 f) (s : Picks f x a b) (u : Picks f y c d)
    (r : Test k g) (h : k ≤ 6) : g a x + g b x = g c y + g d y := by
  rw [← picked_sum s (fun i => g i x),← picked_sum u (fun i => g i y)]
  exact total t (cost.mul r) (by omega)

assert_kernel_only transfer

end Select

end Spectral

end Law

end
end TetraStereo.Four
