import TetraStereo.Combinatorics.FourLawVLocal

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

def Ortho (x : ZMod n → Bool) (F : Fin r → Scalar n) :=
  ∀ i j, ∑ z ∈ blocks x, F i z * F j z = if i = j then 1 else 0

def kernel (F : Fin r → Scalar n) (b : ZMod n → Bool) : Scalar n :=
  fun z => ∑ i, F i b * F i z

def effect (x : ZMod n → Bool) (F : Fin r → Scalar n) (s : ZMod n) (i j : Fin r) :=
  ∑ z ∈ blocks x, raw s z * (F i z * F j z)

/-- The unnormalized sum of traces of A_s - A_s² for compressed site indicators. -/
def uncertainty (x : ZMod n → Bool) (F : Fin r → Scalar n) : ℝ :=
  ∑ s, ((∑ i, effect x F s i i) - ∑ i, ∑ j, effect x F s i j ^ 2)

theorem trace (h : Ortho x F) : ∑ b ∈ blocks x, kernel F b b = (r : ℝ) := by
  unfold Ortho at h
  unfold kernel
  rw [sum_comm]
  simp [h]

theorem reproduces (h : Ortho x F) (b : ZMod n → Bool) :
    ∑ z ∈ blocks x, kernel F b z ^ 2 = kernel F b b := by
  unfold Ortho at h
  have rep (i) : ∑ z ∈ blocks x, F i z * kernel F b z = F i b := by
    unfold kernel
    simp_rw [mul_sum,mul_left_comm (F i _)]
    rw [sum_comm]
    simp_rw [← mul_sum,h]
    simp
  have ex (z) : kernel F b z ^ 2 = ∑ i, F i b * (F i z * kernel F b z) := by
    rw [sq]
    conv_lhs => lhs;unfold kernel
    rw [sum_mul]
    simp only [mul_assoc]
  simp_rw [ex]
  rw [sum_comm]
  simp_rw [← mul_sum,rep]
  rfl

theorem overlap (x : ZMod n → Bool) (F : Fin r → Scalar n) (s : ZMod n) :
    ∑ b ∈ blocks x, ∑ z ∈ blocks x, raw s b * raw s z * kernel F b z ^ 2 =
      ∑ i, ∑ j, effect x F s i j ^ 2 := by
  let g := fun i j b => raw s b * (F i b * F j b)
  have e (b z) : raw s b * raw s z * kernel F b z ^ 2 =
      ∑ i, ∑ j, g i j b * g i j z := by
    rw [sq,kernel,sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [mul_sum,mul_sum]
      exact sum_congr rfl fun j _ => by unfold g;ring
  have a (b) : ∑ z ∈ blocks x, raw s b * raw s z * kernel F b z ^ 2 =
      ∑ i, ∑ j, g i j b * effect x F s i j := by
    simp_rw [e]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [sum_comm];simp only [← mul_sum];rfl
  simp_rw [a]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_comm];simp only [← sum_mul,sq];rfl

assert_kernel_only overlap

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
