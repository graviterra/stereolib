import TetraStereo.Combinatorics.FourLawSZShiftTriples
import TetraStereo.Combinatorics.FourLawSZShiftLaw

/-! Direct finite-sum expansion for the degree-eight argument.
The remaining degree-twelve polynomial is the fourth power of a
Vandermonde determinant on three marks. -/
namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)}

def Vdm (X : Finset (ZMod p)) : ZMod p :=
  ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, (a-b)^4*(b-c)^4*(c-a)^4

theorem s1 (cx : ∑ a ∈ X, a = 0) : S X 1 = 0 := by simpa only [S,pow_one] using cx

theorem mono2 (X : Finset (ZMod p)) (n : ZMod p) (i j : ℕ) :
    (∑ a ∈ X, ∑ b ∈ X, n * a^i * b^j) = n * S X i * S X j := by
  unfold S
  simp only [← mul_sum]
  rw [← sum_mul, ← mul_sum]

theorem mono3 (X : Finset (ZMod p)) (n : ZMod p) (i j k : ℕ) :
    (∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, n * a^i * b^j * c^k) = n * S X i * S X j * S X k := by
  have inner (a b : ZMod p) : (∑ c ∈ X, n*a^i*b^j*c^k) = (n*a^i*b^j)*S X k := by
    rw [← mul_sum];rfl
  simp only [inner, ← sum_mul]
  rw [mono2]

theorem expandC2 (cx : ∑ a ∈ X, a = 0) :
    C X 2 =
      2*X.card*S X 3 := by
  have form (a b : ZMod p) : (a-b)^2*(a+b) =
      (1) * a^3 * b^0 +
      (-1) * a^2 * b^1 +
      (-1) * a^1 * b^2 +
      (1) * a^0 * b^3 := by ring
  unfold C
  simp only [form, sum_add_distrib, mono2, S_zero, s1 cx]
  ring

theorem expandB4 (cx : ∑ a ∈ X, a = 0) :
    B X 4 =
      2*X.card*S X 4+6*(S X 2)^2 := by
  have form (a b : ZMod p) : (a-b)^4 =
      (1) * a^4 * b^0 +
      (-4) * a^3 * b^1 +
      (6) * a^2 * b^2 +
      (-4) * a^1 * b^3 +
      (1) * a^0 * b^4 := by ring
  unfold B
  simp only [form, sum_add_distrib, mono2, S_zero, s1 cx]
  ring

theorem expandB6 (cx : ∑ a ∈ X, a = 0) :
    B X 6 =
      2*X.card*S X 6+30*S X 2*S X 4-20*(S X 3)^2 := by
  have form (a b : ZMod p) : (a-b)^6 =
      (1) * a^6 * b^0 +
      (-6) * a^5 * b^1 +
      (15) * a^4 * b^2 +
      (-20) * a^3 * b^3 +
      (15) * a^2 * b^4 +
      (-6) * a^1 * b^5 +
      (1) * a^0 * b^6 := by ring
  unfold B
  simp only [form, sum_add_distrib, mono2, S_zero, s1 cx]
  ring

theorem expandB8 (cx : ∑ a ∈ X, a = 0) :
    B X 8 =
      2*X.card*S X 8+56*S X 2*S X 6-112*S X 3*S X 5+70*(S X 4)^2 := by
  have form (a b : ZMod p) : (a-b)^8 =
      (1) * a^8 * b^0 +
      (-8) * a^7 * b^1 +
      (28) * a^6 * b^2 +
      (-56) * a^5 * b^3 +
      (70) * a^4 * b^4 +
      (-56) * a^3 * b^5 +
      (28) * a^2 * b^6 +
      (-8) * a^1 * b^7 +
      (1) * a^0 * b^8 := by ring
  unfold B
  simp only [form, sum_add_distrib, mono2, S_zero, s1 cx]
  ring

theorem expandC4 (cx : ∑ a ∈ X, a = 0) :
    C X 4 =
      2*X.card*S X 5+4*S X 2*S X 3 := by
  have form (a b : ZMod p) : (a-b)^4*(a+b) =
      (1) * a^5 * b^0 +
      (-3) * a^4 * b^1 +
      (2) * a^3 * b^2 +
      (2) * a^2 * b^3 +
      (-3) * a^1 * b^4 +
      (1) * a^0 * b^5 := by ring
  unfold C
  simp only [form, sum_add_distrib, mono2, S_zero, s1 cx]
  ring

theorem expandC6 (cx : ∑ a ∈ X, a = 0) :
    C X 6 =
      2*X.card*S X 7+18*S X 2*S X 5-10*S X 3*S X 4 := by
  have form (a b : ZMod p) : (a-b)^6*(a+b) =
      (1) * a^7 * b^0 +
      (-5) * a^6 * b^1 +
      (9) * a^5 * b^2 +
      (-5) * a^4 * b^3 +
      (-5) * a^3 * b^4 +
      (9) * a^2 * b^5 +
      (-5) * a^1 * b^6 +
      (1) * a^0 * b^7 := by ring
  unfold C
  simp only [form, sum_add_distrib, mono2, S_zero, s1 cx]
  ring

theorem expandVdm (cx : ∑ a ∈ X, a = 0) :
    Vdm X =
      18*(S X 2)^2*S X 8 - 48*S X 2*S X 3*S X 7 - 132*S X 2*S X 4*S X 6 +
      144*S X 2*(S X 5)^2 + 144*(S X 3)^2*S X 6 - 216*S X 3*S X 4*S X 5 +
      90*(S X 4)^3 + 6*X.card*S X 4*S X 8 - 24*X.card*S X 5*S X 7 + 18*X.card*(S X 6)^2 := by
  have form (a b c : ZMod p) : (a-b)^4*(b-c)^4*(c-a)^4 =
      (1) * a^8 * b^4 * c^0 +
      (-4) * a^8 * b^3 * c^1 +
      (6) * a^8 * b^2 * c^2 +
      (-4) * a^8 * b^1 * c^3 +
      (1) * a^8 * b^0 * c^4 +
      (-4) * a^7 * b^5 * c^0 +
      (12) * a^7 * b^4 * c^1 +
      (-8) * a^7 * b^3 * c^2 +
      (-8) * a^7 * b^2 * c^3 +
      (12) * a^7 * b^1 * c^4 +
      (-4) * a^7 * b^0 * c^5 +
      (6) * a^6 * b^6 * c^0 +
      (-8) * a^6 * b^5 * c^1 +
      (-22) * a^6 * b^4 * c^2 +
      (48) * a^6 * b^3 * c^3 +
      (-22) * a^6 * b^2 * c^4 +
      (-8) * a^6 * b^1 * c^5 +
      (6) * a^6 * b^0 * c^6 +
      (-4) * a^5 * b^7 * c^0 +
      (-8) * a^5 * b^6 * c^1 +
      (48) * a^5 * b^5 * c^2 +
      (-36) * a^5 * b^4 * c^3 +
      (-36) * a^5 * b^3 * c^4 +
      (48) * a^5 * b^2 * c^5 +
      (-8) * a^5 * b^1 * c^6 +
      (-4) * a^5 * b^0 * c^7 +
      (1) * a^4 * b^8 * c^0 +
      (12) * a^4 * b^7 * c^1 +
      (-22) * a^4 * b^6 * c^2 +
      (-36) * a^4 * b^5 * c^3 +
      (90) * a^4 * b^4 * c^4 +
      (-36) * a^4 * b^3 * c^5 +
      (-22) * a^4 * b^2 * c^6 +
      (12) * a^4 * b^1 * c^7 +
      (1) * a^4 * b^0 * c^8 +
      (-4) * a^3 * b^8 * c^1 +
      (-8) * a^3 * b^7 * c^2 +
      (48) * a^3 * b^6 * c^3 +
      (-36) * a^3 * b^5 * c^4 +
      (-36) * a^3 * b^4 * c^5 +
      (48) * a^3 * b^3 * c^6 +
      (-8) * a^3 * b^2 * c^7 +
      (-4) * a^3 * b^1 * c^8 +
      (6) * a^2 * b^8 * c^2 +
      (-8) * a^2 * b^7 * c^3 +
      (-22) * a^2 * b^6 * c^4 +
      (48) * a^2 * b^5 * c^5 +
      (-22) * a^2 * b^4 * c^6 +
      (-8) * a^2 * b^3 * c^7 +
      (6) * a^2 * b^2 * c^8 +
      (-4) * a^1 * b^8 * c^3 +
      (12) * a^1 * b^7 * c^4 +
      (-8) * a^1 * b^6 * c^5 +
      (-8) * a^1 * b^5 * c^6 +
      (12) * a^1 * b^4 * c^7 +
      (-4) * a^1 * b^3 * c^8 +
      (1) * a^0 * b^8 * c^4 +
      (-4) * a^0 * b^7 * c^5 +
      (6) * a^0 * b^6 * c^6 +
      (-4) * a^0 * b^5 * c^7 +
      (1) * a^0 * b^4 * c^8 := by ring
  unfold Vdm
  simp (config := {maxSteps := 200000}) only [form, sum_add_distrib, mono3, S_zero, s1 cx]
  ring

assert_kernel_only expandVdm

end
end TetraStereo.Four.Midpoint
