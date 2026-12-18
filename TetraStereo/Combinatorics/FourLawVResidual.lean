import TetraStereo.Combinatorics.FourLawVSpread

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

abbrev MatrixK (n : ℕ) := (ZMod n → Bool) → Scalar n

def resid (P : MatrixK n) (b z : ZMod n → Bool) : ℝ := (if b = z then 1 else 0) - P b z

theorem residual (x : ZMod n → Bool) :
    ∃ P : MatrixK n, (∀ b, Order raw 2 (P b)) ∧
      (∀ b, ∑ z ∈ blocks x, P b z ^ 2 = P b b) ∧
      (∑ b ∈ blocks x, P b b = (capacity x : ℝ)) ∧
      ∀ b ∈ blocks x, ∀ z ∈ blocks x,
        ∑ a ∈ blocks x, resid P b a * resid P z a = resid P b z := by
  obtain ⟨F,h,e⟩ := basis x
  let P := fun b z => ∑ i, F i b * F i z
  have rep (b) (i) : ∑ z ∈ blocks x, F i z * P b z = F i b := by
    unfold P
    simp_rw [mul_sum,mul_left_comm (F i _)]
    rw [sum_comm]
    simp_rw [← mul_sum,e]
    simp
  have gram (b z) : ∑ a ∈ blocks x, P b a * P z a = P b z := by
    have ex (a) : P b a * P z a = ∑ i, F i b * (F i a * P z a) := by
      conv_lhs => lhs;unfold P
      rw [sum_mul]
      simp only [mul_assoc]
    simp_rw [ex]
    rw [sum_comm]
    simp_rw [← mul_sum,rep]
    rfl
  refine ⟨P,fun b => Order.sum' _ (f := fun i z => F i b * F i z)
    (fun i => (Order.const _).mul (h i)),fun b => by simpa only [sq] using gram b b,?_,?_⟩
  · unfold P
    rw [sum_comm]
    simp [e]
  intro b hb z hz
  have sym : P z b = P b z := by unfold P; simp_rw [mul_comm (F _ z)]
  unfold resid
  simp only [sub_mul,mul_sub,sum_sub_distrib,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
    sum_ite_eq,if_pos hb,if_pos hz,gram,sym]
  simp

assert_kernel_only residual

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
