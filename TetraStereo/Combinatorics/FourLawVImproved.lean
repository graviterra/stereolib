import TetraStereo.Combinatorics.FourLawVSchur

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

theorem row_balance {P : MatrixK n} {b : ZMod n → Bool} (hb : b ∈ blocks x)
    (h : ∑ z ∈ blocks x, P b z ^ 2 = P b b) (s : ℝ) :
    ∑ z ∈ blocks x, (s - missing b z) * resid P b z ^ 2 =
      (∑ z ∈ blocks x, margin b (P b) z) + s - (1+s)*P b b := by
  have e (z) : (s - missing b z) * resid P b z ^ 2 = margin b (P b) z +
      (s-1)*P b z^2 + if b=z then s*(1-2*P b b) else 0 := by
    unfold resid margin
    by_cases g : b = z
    · subst z;simp only [missing_self,if_true];ring
    simp only [if_neg g];ring
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,h,sum_ite_eq,if_pos hb]
  ring

/-- Simultaneously control every rooted fit using the complementary
projection. Centering the site indicators gives a free parameter t. -/
theorem defect (fail : ¬ Wins x) (t : ℝ) :
    (capacity x : ℝ) ≤ spread x t * ((blocks x).card - (capacity x : ℝ)) := by
  obtain ⟨P,c,h,r,e⟩ := residual x
  have upper (b) (hb : b ∈ blocks x) :
      ∑ z ∈ blocks x, (spread x t - missing b z) * resid P b z ^ 2 ≤
        spread x t - (1+spread x t)*P b b := by
    have low : ∑ z ∈ blocks x, margin b (P b) z ≤ 0 :=
      le_of_not_gt (fun pos => fail ⟨b,hb,_,c b,pos⟩)
    rw [row_balance hb (h b)]
    linarith
  have w := (loss e t).trans (sum_le_sum upper)
  rw [sum_sub_distrib,← mul_sum,r,sum_const,nsmul_eq_mul] at w
  linarith

def Tight (x : ZMod n → Bool) := ∃ t : ℝ,
  spread x t * ((blocks x).card - (capacity x : ℝ)) < (capacity x : ℝ)

theorem tight_six (odd : Odd n) (h : Tight x) (y : ZMod n → Bool) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y := by
  obtain ⟨t,lt⟩ := h
  exact six odd (by by_contra bad;exact lt.not_ge (defect bad t)) y

theorem quarter_six (odd : Odd n)
    (h : ((n:ℝ) - 1)*((blocks x).card - (capacity x : ℝ)) < 4 * (capacity x : ℝ))
    (y : ZMod n → Bool) : parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y := by
  apply tight_six odd _ y
  exact ⟨1/2,by rw [half];linarith⟩

assert_kernel_only defect
assert_kernel_only tight_six
assert_kernel_only quarter_six
#print axioms quarter_six

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
