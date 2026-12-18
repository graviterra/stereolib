import TetraStereo.Combinatorics.FourLawUEnergy

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}

theorem expand_missing (b z : ZMod n → Bool) :
    missing b z = ∑ s, (raw s b - raw s b * raw s z) := by
  unfold missing ones
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by cases e : b i <;> simp [raw,e]

theorem leakage (h : Ortho x F) (s : ZMod n) :
    ∑ b ∈ blocks x, ∑ z ∈ blocks x, (raw s b - raw s b * raw s z) * kernel F b z ^ 2 =
      (∑ i, effect x F s i i) - ∑ i, ∑ j, effect x F s i j ^ 2 := by
  simp only [sub_mul,sum_sub_distrib,← mul_sum,reproduces h]
  rw [overlap]
  simp only [kernel,effect,mul_sum]
  rw [sum_comm (s := blocks x) (t := univ)]

theorem cost_eq (h : Ortho x F) :
    ∑ b ∈ blocks x, ∑ z ∈ blocks x, missing b z * kernel F b z ^ 2 =
      uncertainty x F := by
  simp only [expand_missing,sum_mul]
  unfold uncertainty
  simp_rw [← leakage h]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem score (h : Ortho x F) :
    ∑ b ∈ blocks x, ∑ z ∈ blocks x, margin b (kernel F b) z =
      (r : ℝ) - uncertainty x F := by
  have e (b z) : margin b (kernel F b) z =
      kernel F b z ^ 2 - missing b z * kernel F b z ^ 2 := by unfold margin; ring
  simp only [e,sum_sub_distrib,reproduces h,trace h,cost_eq h]

theorem win (o : ∀ i, Order raw 2 (F i)) (h : Ortho x F)
    (low : uncertainty x F < (r : ℝ)) : Wins x := by
  by_contra no
  have a : ∑ b ∈ blocks x, ∑ z ∈ blocks x, margin b (kernel F b) z ≤ 0 := by
    refine sum_nonpos fun b hb => le_of_not_gt fun pos => no ⟨b,hb,_,?_,pos⟩
    exact Order.sum' _ (f := fun i z => F i b * F i z)
      fun i => (Order.const _).mul (o i)
  rw [score h] at a
  exact (sub_pos.mpr low).not_ge a

theorem uncertainty_six (odd : Odd n) (o : ∀ i, Order raw 2 (F i)) (h : Ortho x F)
    (low : uncertainty x F < (r : ℝ)) (y : ZMod n → Bool) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y :=
  six odd (win o h low) y

assert_kernel_only score
assert_kernel_only uncertainty_six
#print axioms uncertainty_six

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
