import TetraStereo.Engine.RingRotorSplitCost

/-!
# Two-sided information bounds on every prefix

For each step put r = drift ratio, e = normalized displacement variance.
For the prefix products P_i define the two sums
  W = Σ (a+r_i)² P_i²,   Q = Σ e_i / P_{i+1}²
with P₀ = 1. Only the order of the two scalar operations addition of
information and addition of reciprocal information matters for the bounds.
No size, regularity or common scaling requirement is made on the variances.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Response
open Bridge

def shunt (q x : ℝ) := x / (1+q*x)

variable {a e r q s x y : ℝ}

theorem nonneg (hq : 0 ≤ q) (hx : 0 ≤ x) : 0 ≤ shunt q x := by
  unfold shunt
  positivity

theorem mono (hq : 0 ≤ q) (hx : 0 ≤ x) (hxy : x ≤ y) : shunt q x ≤ shunt q y := by
  have hy := hx.trans hxy
  rw [shunt,shunt,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem join (hq : 0 ≤ q) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    shunt q (shunt s x) = shunt (q+s) x := by
  have h := nonneg hs hx
  rw [shunt,shunt,shunt]
  field_simp
  ring

theorem rescale (hr : 0 < r) :
    r^2 * shunt q x = shunt (q/r^2) (r^2*x) := by
  rw [shunt,shunt,← mul_div_assoc]
  congr 2
  field_simp

theorem add_le (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    shunt q (x+y) ≤ x + shunt q y := by
  rw [shunt,shunt,add_div' _ _ _ (by positivity : (1+q*y) ≠ 0),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [show 0 ≤ q*x^2 by positivity,show 0 ≤ q*x*y by positivity,
    show 0 ≤ q^2*x^2*y by positivity, show 0 ≤ q^2*x*y^2 by positivity]

theorem local_bounds (ha : 0 ≤ a) (he : 0 ≤ e) (hr : 0 < r) (hx : 0 ≤ x) :
    shunt (e/r^2) ((r+a)^2+r^2*x) ≤ step a e r x ∧
    step a e r x ≤ (r+a)^2 + r^2 * shunt e x := by
  constructor
  · have h₀ : 1+e+e*x ≤ 1+e/r^2*((r+a)^2+r^2*x) := by
      have h : 1 ≤ (r+a)^2/r^2 := (one_le_div (by positivity)).mpr (by nlinarith)
      have hh : 1+e/r^2*((r+a)^2+r^2*x) = 1+e*((r+a)^2/r^2)+e*x := by
        field_simp
        ring
      rw [hh]
      linarith [mul_le_mul_of_nonneg_left h he]
    exact div_le_div₀ (by positivity) (by nlinarith [show 0 ≤ e*a^2*x by positivity]) (by positivity) h₀
  · have h₀ : (r+a)^2 + (r^2+e*a^2)*x ≤ (r+a)^2*(1+e*x) + r^2*x := by
      nlinarith only [show 0 ≤ r*a*e*x by positivity,show 0 ≤ r^2*e*x by positivity]
    rw [step,shunt,← mul_div_assoc,add_div' _ _ _ (by positivity : (1+e*x) ≠ 0)]
    exact div_le_div₀ (by positivity) h₀ (by positivity) (by linarith)

assert_kernel_only local_bounds
end TetraStereo.Engine.RingSaddle.Response
