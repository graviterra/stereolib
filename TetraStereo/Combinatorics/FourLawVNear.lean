import TetraStereo.Combinatorics.FourLawVResults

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

theorem far_margin (tie : Tie6 x y) {b : ZMod n → Bool} {d : ℝ} (o : Order raw 2 f)
    (far : ∀ z ∈ blocks y, d ≤ missing b z) :
    ∑ z ∈ blocks x, margin b f z ≤ (1 - d) * ∑ z ∈ blocks x, f z ^ 2 := by
  let g := fun z => margin b f z - (1 - d) * f z ^ 2
  have low : Order raw 5 g := by
    unfold g
    simp only [sq]
    exact (score_cost b o).sub (((Order.const _).mul (o.mul o)).raise (by decide))
  by_contra! h
  have a := lifted tie g low (by unfold g; rw [sum_sub_distrib,← mul_sum];exact sub_pos.mpr h)
  apply a.not_ge
  refine sum_nonpos (fun z hz => ?_)
  unfold g margin
  rw [sub_nonpos,mul_comm (1-d)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (far z hz) 1) (sq_nonneg _)

/-- A universal distance estimate, even for ranks too low for exact recovery. -/
theorem separation (tie : Tie6 x y) {d : ℝ} (far : ∀ b ∈ blocks x, ∀ z ∈ blocks y,
    d ≤ missing b z) (t : ℝ) :
    d * capacity x ≤ spread x t * ((blocks x).card - (capacity x : ℝ)) := by
  obtain ⟨P,c,h,r,e⟩ := residual x
  have upper (b) (hb : b ∈ blocks x) :
      ∑ z ∈ blocks x, (spread x t - missing b z) * resid P b z ^ 2 ≤
        spread x t - (d+spread x t)*P b b := by
    have low := far_margin tie (c b) (far b hb)
    rw [h b] at low
    rw [row_balance hb (h b)]
    linarith
  have w := (loss e t).trans (sum_le_sum upper)
  rw [sum_sub_distrib,← mul_sum,r,sum_const,nsmul_eq_mul] at w
  linarith

theorem nearby (tie : Tie6 x y) (d : ℕ) (t : ℝ)
    (h : spread x t * ((blocks x).card - (capacity x : ℝ)) <
      ((d : ℝ) + 1) * capacity x) :
    ∃ b ∈ blocks x, ∃ z ∈ blocks y, (ones b \ ones z).card ≤ d := by
  by_contra! far
  apply h.not_ge
  apply separation tie _ t
  intro b hb z hz
  rw [missing_eq]
  exact_mod_cast Nat.succ_le_of_lt (far b hb z hz)

theorem one_exchange (tie : Tie6 x y) (bad : x ∉ views y) (t : ℝ)
    (h : spread x t * ((blocks x).card - (capacity x : ℝ)) < 2 * capacity x) :
    ∃ b ∈ blocks x, ∃ z ∈ blocks y, (ones b \ ones z).card = 1 ∧ (ones z \ ones b).card = 1 := by
  obtain ⟨b,hb,z,hz,le⟩ := nearby tie 1 t (by norm_num;exact h)
  have e := (block_wt hb).trans (tie.same.trans (block_wt hz).symm)
  have ne : b ≠ z := by rintro rfl;exact bad (common (block_view hb) (block_view hz))
  have a := apart e ne
  rw [missing_eq] at a
  have one : (ones b \ ones z).card = 1 := le_antisymm le (by exact_mod_cast a)
  rw [wt_card,wt_card] at e
  have card : (ones b).card = (ones z).card := by exact_mod_cast e
  have i := card_sdiff_add_card_inter (ones b) (ones z)
  have j := card_sdiff_add_card_inter (ones z) (ones b)
  rw [inter_comm] at i
  exact ⟨b,hb,z,hz,one,by omega⟩

assert_kernel_only separation
assert_kernel_only nearby
assert_kernel_only one_exchange
#print axioms one_exchange

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
