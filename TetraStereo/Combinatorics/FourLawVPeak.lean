import TetraStereo.Combinatorics.FourLawVWeighted

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}

theorem peak {b : ZMod n → Bool} (hb : b ∈ blocks x) (o : Order raw 2 f)
    (h : (wt x - 2) * (∑ z ∈ blocks x, f z ^ 2) < (wt x - 1) * f b ^ 2) : Wins x := by
  refine ⟨b,hb,f,o,?_⟩
  let L := fun z => (2 - wt x) * f z ^ 2 + if z = b then (wt x - 1) * f b ^ 2 else 0
  have le : ∑ z ∈ blocks x, L z ≤ ∑ z ∈ blocks x, margin b f z := by
    refine sum_le_sum (fun z hz => ?_)
    unfold L margin
    by_cases eq : z = b
    · rw [if_pos eq,eq,missing_self]
      exact le_of_eq (by ring)
    rw [if_neg eq,add_zero,mul_comm (2 - wt x)]
    have a := bound (blocks_spec.mp hb).2 (blocks_spec.mp hz).2
    rw [block_wt hb] at a
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  apply lt_of_lt_of_le _ le
  unfold L
  rw [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos hb]
  linarith

theorem exact_fit {b : ZMod n → Bool} (hb : b ∈ blocks x) (o : Order raw 2 f)
    (yes : f b ≠ 0) (no : ∀ z ∈ blocks x, z ≠ b → f z = 0) : Wins x := by
  apply peak hb o
  rw [sum_eq_single_of_mem b hb (fun z hz ne => by rw [no z hz ne,zero_pow (by decide)])]
  nlinarith [sq_pos_of_ne_zero yes]

/-- A failed reconstruction forces a bound at every rooted view. -/
theorem dispersed (w : ¬ Wins x) {b : ZMod n → Bool} (hb : b ∈ blocks x)
    (o : Order raw 2 f) (proj : ∑ z ∈ blocks x, f z ^ 2 = f b) :
    (wt x - 1) * f b ≤ wt x - 2 := by
  have lower : 2 ≤ wt x := by
    by_contra! low
    exact w (peak hb (f := fun _ => 1) ((Order.const _).raise (by decide)) (by
      have t : 1 ≤ wt x := by
        rw [← block_wt hb,wt_card]
        exact_mod_cast card_pos.mpr (show (ones b).Nonempty from
          ⟨0,mem_filter.mpr ⟨mem_univ _,(blocks_spec.mp hb).2⟩⟩)
      have c : (0:ℝ) < (blocks x).card := by exact_mod_cast card_pos.mpr ⟨b,hb⟩
      simp only [one_pow,sum_const,nsmul_eq_mul,mul_one]
      nlinarith))
  have pos : 0 ≤ f b := proj ▸ sum_nonneg (fun z _ => sq_nonneg (f z))
  rcases pos.eq_or_lt with e|e
  · rw [← e,mul_zero];linarith
  by_contra! h
  apply w (peak hb o ?_)
  rw [proj,sq,← mul_assoc]
  exact mul_lt_mul_of_pos_right h e

assert_kernel_only peak
assert_kernel_only dispersed

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
