import TetraStereo.Combinatorics.UniversalMolResonancePhaseShiftAux

/-!
# The two weak-exchange polynomials through degree three

On 0 ≤ y < x, the two levels at -2x+y/2 separate at order z²,
except at y = x/2. This file verifies finite polynomial identities
and the nonvanishing linear terms in the energy argument at z = 0.
Analytic continuation of simple roots is discussed in the manuscript.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift.Weak
noncomputable section
set_option maxHeartbeats 2000000

def c₀ (x y : ℝ) := -(7*x-4*y)/(24*x*(x-y))
def k₀ (x y : ℝ) := -(2*x-5*y)/(36*x^2*(x-y))
def c₁ (x y : ℝ) := -(29*x-28*y)/(72*x*(x-y))
def k₁ (x y : ℝ) := -(50*x-61*y)/(324*x^2*(x-y))
def trial (x y z c k : ℝ) := -2*x+y/2 + c*z^2 + k*z^3

def Ptail (x y z c k : ℝ) : ℝ :=
    ((20*c^2*x - 8*c^2*y + 5*c + 20*k*x - 20*k*y)/4)
    + ((-10*c^2 + 40*c*k*x - 16*c*k*y + 5*k)/4)*z^1
    + (-c^3 - 5*c*k + 5*k^2*x - 2*k^2*y)*z^2
    + (-k*(6*c^2 + 5*k)/2)*z^3
    + (-3*c*k^2)*z^4
    + (-k^3)*z^5
def Qtail (x y z c k : ℝ) : ℝ :=
    ((108*c^2*x^2 - 72*c^2*x*y + 21*c*x + 8*c*y + 76*k*x^2 - 76*k*x*y + 2)/8)
    + ((-78*c^2*x + 40*c^2*y + 216*c*k*x^2 - 144*c*k*x*y - 17*c + 21*k*x + 8*k*y)/8)*z^1
    + ((-52*c^3*x + 16*c^3*y - 2*c^2 - 156*c*k*x + 80*c*k*y + 108*k^2*x^2 - 72*k^2*x*y - 17*k)/8)*z^2
    + (-(-10*c^3 + 78*c^2*k*x - 24*c^2*k*y + 2*c*k + 39*k^2*x - 20*k^2*y)/4)*z^3
    + (-(-4*c^4 - 30*c^2*k + 78*c*k^2*x - 24*c*k^2*y + k^2)/4)*z^4
    + (-k*(-8*c^3 - 15*c*k + 13*k^2*x - 4*k^2*y)/2)*z^5
    + (k^2*(12*c^2 + 5*k)/2)*z^6
    + (4*c*k^3)*z^7
    + (k^4)*z^8


theorem singlet_residual (x y z c k : ℝ) :
    P x y z (A x y z - trial x y z c k) =
      -(24*c*x*(x-y)+7*x-4*y)*z^2/4 +
      (40*c*(x-y)-48*k*x*(x-y)+9)*z^3/8 + z^4*Ptail x y z c k := by
  unfold P R A trial Ptail r d a ell
  ring

theorem triplet_residual (x y z c k : ℝ) :
    Q x y z (A x y z - trial x y z c k) =
      -x*(72*c*x*(x-y)+29*x-28*y)*z^2/8 +
      (152*c*x*(x-y)-144*k*x^2*(x-y)+39*x-32*y)*z^3/16 + z^4*Qtail x y z c k := by
  unfold Q P R A trial Qtail r d a b ell
  ring

theorem decoupled_factors (x y s : ℝ) :
    P x y 0 s = (s+2*x+y)*(s+x-y)*(s-(x-y)) ∧
    Q x y 0 s = (s+x/2+y)*((s+2*x+y)*(s+x-y)*(s-(x-y))) := by
  unfold Q P R r d a b
  constructor <;> ring

theorem cancellations (x y z : ℝ) (hx : 0 < x) (hy : y < x) :
    P x y z (A x y z - trial x y z (c₀ x y) (k₀ x y)) =
      z^4*Ptail x y z (c₀ x y) (k₀ x y) ∧
    Q x y z (A x y z - trial x y z (c₁ x y) (k₁ x y)) =
      z^4*Qtail x y z (c₁ x y) (k₁ x y) := by
  have hn := (sub_pos.mpr hy).ne'
  rw [singlet_residual,triplet_residual]
  constructor <;> apply add_eq_right.mpr
  · unfold c₀ k₀; field_simp; ring
  · unfold c₁ k₁; field_simp; ring

theorem gap (x y z : ℝ) (hx : 0 < x) (hy : y < x) :
    trial x y z (c₁ x y) (k₁ x y) - trial x y z (c₀ x y) (k₀ x y) =
    (2*y-x)*z^2/(9*x*(x-y)) - 4*(2*x-y)*z^3/(81*x^2*(x-y)) := by
  have hn := (sub_pos.mpr hy).ne'
  unfold trial c₀ k₀ c₁ k₁
  field_simp
  ring

theorem half (x z : ℝ) (hx : 0 < x) :
    trial x (x/2) z (c₁ x (x/2)) (k₁ x (x/2)) -
      trial x (x/2) z (c₀ x (x/2)) (k₀ x (x/2)) = -4*z^3/(27*x^2) := by
  rw [gap x _ z hx (by linarith)]
  rw [show x-x/2=x/2 by ring]
  field_simp
  ring

assert_kernel_only singlet_residual
assert_kernel_only triplet_residual
assert_kernel_only decoupled_factors
assert_kernel_only cancellations
assert_kernel_only gap
assert_kernel_only half
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift.Weak
