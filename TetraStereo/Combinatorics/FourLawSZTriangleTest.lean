import TetraStereo.Combinatorics.FourLawSZTriangleRaw
import TetraStereo.Combinatorics.FourLawSZShiftFinal

/-! A one-sided cubic obstruction certified by ordinary six-site counts. -/
namespace TetraStereo.Four.Midpoint
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)}

def cubicSum (X : Finset (ZMod p)) (w : ZMod p → ZMod p → ZMod p) :=
  ∑ a ∈ X, ∑ b ∈ X, ∑ c ∈ X, w (a-c) (b-c)

def CubicWitness (X : Finset (ZMod p)) : Prop :=
  ∃ w : ZMod p → ZMod p → ZMod p, (∀ x y u, u ≠ 0 → w (x*u) (y*u) * u^3 = w x y) ∧
    cubicSum X w ≠ 0

/-- A witness of inverse weight three transfers the vanishing of the third
moment. Use the cubic triple weight (d-e)^2(d+e-2f) in the opposite slots. -/
theorem CubicWitness.zero (h : CubicWitness X) (a : Aligned X Y)
    (tie : SixData X Y (ZMod p)) (zero : S Y 3 = 0) : S X 3 = 0 := by
  obtain ⟨w,hw,nz⟩ := h
  let W (z : Six (ZMod p)) :=
    w (z.1.1-z.2.1.1) (z.1.2-z.2.1.1) * ((z.2.1.2-z.2.2.1)^2 * (z.2.1.2+z.2.2.1-2*z.2.2.2))
  have inv (s u : ZMod p) (hu : u ≠ 0) (z : Six (ZMod p)) : W (act s u z) = W z := by
    have sub (x y : ZMod p) : s+x*u-(s+y*u)=(x-y)*u := by ring
    have add (x y t : ZMod p) : s+x*u+(s+y*u)-2*(s+t*u)=(x+y-2*t)*u := by ring
    simp only [W,act,sub,add]
    linear_combination ((z.2.1.2-z.2.2.1)^2 * (z.2.1.2+z.2.2.1-2*z.2.2.2)) *
      hw (z.1.1-z.2.1.1) (z.1.2-z.2.1.1) u hu
  have prod (Z : Finset (ZMod p)) :
      (∑ z ∈ tuples Z, W z) = cubicSum Z w * H Z 2 := by
    simp only [tuples,sum_product,W,cubicSum,H,sum_mul]
    simp only [mul_sum]
  have q := tie W inv
  rw [prod,prod,H_eq a.cx,H_eq a.cy,expandC2 a.cx,expandC2 a.cy,zero,
    mul_zero,mul_zero,mul_zero] at q
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp q).resolve_left nz)).resolve_left
    a.nz)).resolve_left (mul_ne_zero a.two a.nz)

/-- The hypotheses on the reference set alone, in power sums. The
nonsquare tested here is (-2 μ₄) times the square of 12 times the weight. -/
def CubicTest (X : Finset (ZMod p)) : Prop :=
  (¬ IsSquare (-12 * X.card * S X 4)) ∧
    (X.card * S X 5 ≠ 4*S X 2*S X 3 ∨ S X 3 = 0 ∨ CubicWitness X)

theorem CubicTest.eq (t : CubicTest X) (a : Aligned X Y)
    (tie : SixData X Y (ZMod p)) (eight : Visible X Y 8) (ten : Visible X Y 10) :
    (S X 3)^2 = (S Y 3)^2 := by
  by_contra bad
  have q := a.cubic_raw eight ten bad
  have zero : S Y 3 = 0 := by
    by_contra nz
    apply t.1
    refine ⟨(X.card * S X 5 - 4*S X 2*S X 3) / S Y 3,?_⟩
    rw [← sq,div_pow,q,mul_div_cancel_right₀ _ (pow_ne_zero 2 nz)]
  rw [zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at q
  rcases t.2 with h | h | h
  · exact h (sub_eq_zero.mp (sq_eq_zero_iff.mp q))
  · exact bad (by rw [h,zero])
  · exact bad (by rw [h.zero a tie zero,zero])

assert_kernel_only CubicWitness.zero
assert_kernel_only CubicTest.eq
#print axioms CubicTest.eq
end
end TetraStereo.Four.Midpoint
