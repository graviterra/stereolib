import TetraStereo.Combinatorics.UniversalBinaryStressIdentity

/-!
# The scalar positivity test is one cubic inequality

Twice the quadratic's matrix has diagonal entries 2(a-1), 2b, 2c
and upper entries 1, 1, -1. Its determinant is twice the cubic.
Under the multiplier signs, positivity of both leading pivots follows
even if that determinant vanishes.
-/

namespace TetraStereo.Combinatorics.Universal.Binary.Stress
noncomputable section

def delta (a b c : ℝ) := 4*(a-1)*b*c-a-b-c

private def minor (a b : ℝ) := 4*(a-1)*b-1

variable {a b c : ℝ}

private theorem pos_minor (hb : 0 ≤ b) (hc : 0 ≤ c) (p : PSD a b c) :
    0 < minor a b := by
  by_contra! h
  let t := c+1
  have u : 0 ≤ t := by unfold t; linarith only [hc]
  have q := p (-2*b*t) t 1
  have e : quad a b c (-2*b*t) t 1 = -minor a b * b * t^2 + 2*b*t + 1 := by
    unfold quad minor t
    ring
  rw [e] at q
  linarith only [q,mul_nonneg (mul_nonneg (neg_nonneg.mpr h) hb) (sq_nonneg t),
    mul_nonneg hb u]

theorem PSD.cubic (p : PSD a b c) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ delta a b c := by
  have q := p (-(1+2*b)) (2*a-1) (minor a b)
  have e : quad a b c (-(1+2*b)) (2*a-1) (minor a b) = -(minor a b * delta a b c) := by
    unfold quad delta minor
    ring
  rw [e,neg_nonpos] at q
  exact nonneg_of_mul_nonneg_right q (pos_minor hb hc p)

private theorem squares (a b c x y z : ℝ) :
    (4*(a-1)*minor a b) * (-quad a b c x y z) =
      minor a b * (2*(a-1)*x+y+z)^2 +
      (minor a b*y-(2*a-1)*z)^2 + 4*(a-1)*delta a b c*z^2 := by
  unfold quad minor delta
  ring

theorem psd_of_cubic (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (d : 0 ≤ delta a b c) :
    PSD a b c := by
  have pos : 0 < minor a b * c := by
    unfold minor
    unfold delta at d
    linarith only [d,ha,hb]
  have m := pos_of_mul_pos_left pos hc
  have u : 0 < a-1 := by
    by_contra! z
    unfold minor at m
    linarith only [m,mul_nonpos_of_nonpos_of_nonneg z hb]
  intro x y z
  have h := squares a b c x y z
  have w : 0 ≤ 4*(a-1)*minor a b * (-quad a b c x y z) := by rw [h]; positivity
  exact neg_nonneg.mp (nonneg_of_mul_nonneg_right w (by positivity))

theorem psd_iff (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    PSD a b c ↔ 0 ≤ delta a b c := ⟨fun p => p.cubic hb hc,psd_of_cubic ha hb hc⟩

assert_kernel_only PSD.cubic
assert_kernel_only psd_of_cubic
assert_kernel_only psd_iff
end
end TetraStereo.Combinatorics.Universal.Binary.Stress
