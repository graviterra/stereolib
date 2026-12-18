import TetraStereo.Combinatorics.FourLawVSpace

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

/-- The kernel of the orthogonal projection onto the test space. -/
theorem projector (x : ZMod n → Bool) :
    ∃ P : (ZMod n → Bool) → Scalar n, (∀ b, Order raw 2 (P b)) ∧
      (∀ b, ∑ z ∈ blocks x, P b z ^ 2 = P b b) ∧
      ∑ b ∈ blocks x, P b b = (capacity x : ℝ) := by
  obtain ⟨F,h,e⟩ := basis x
  let P := fun b z => ∑ i, F i b * F i z
  have rep (b) (i) : ∑ z ∈ blocks x, F i z * P b z = F i b := by
    unfold P
    simp_rw [mul_sum,mul_left_comm (F i _)]
    rw [sum_comm]
    simp_rw [← mul_sum,e]
    simp
  refine ⟨P,fun b => Order.sum' _ (f := fun i z => F i b * F i z)
    (fun i => (Order.const _).mul (h i)),fun b => ?_,?_⟩
  · have ex (z) : P b z ^ 2 = ∑ i, F i b * (F i z * P b z) := by
      rw [sq]
      conv_lhs => lhs;unfold P
      rw [sum_mul]
      simp only [mul_assoc]
    simp_rw [ex]
    rw [sum_comm]
    simp_rw [← mul_sum,rep]
    rfl
  unfold P
  rw [sum_comm]
  simp [e]

theorem obstruction (fail : ¬ Wins x) :
    (wt x - 1) * (capacity x : ℝ) ≤ (wt x - 2) * (blocks x).card := by
  obtain ⟨P,costP,rep,trace⟩ := projector x
  have a := sum_le_sum (s := blocks x)
    (fun b hb => dispersed fail hb (costP b) (rep b))
  rwa [← mul_sum,trace,sum_const,nsmul_eq_mul,mul_comm _ (wt x - 2)] at a

def Enough (x : ZMod n → Bool) :=
  (wt x - 2) * (blocks x).card < (wt x - 1) * (capacity x : ℝ)

/-- On any odd ring, including composite lengths, a sufficiently high
rank guarantees recovery against every rival. -/
theorem rank_six (odd : Odd n) (en : Enough x) (y : ZMod n → Bool) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y :=
  six odd (by by_contra bad; exact (not_lt_of_ge (obstruction bad)) en) y

assert_kernel_only projector
assert_kernel_only rank_six
#print axioms rank_six

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
