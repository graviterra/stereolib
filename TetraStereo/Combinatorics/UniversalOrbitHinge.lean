import TetraStereo.Combinatorics.UniversalStereo

/-!
# A labelled equilateral pentagon with three prescribed right angles

Coordinates follow the cycle O, P, T, U, Q. After fixing the right
triangle OPQ, the two other vertices lie on orthogonal unit circles.
The closing edge rules out every common planar position.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

variable {x y z w : ℝ}

def Valid (x y z w : ℝ) : Prop :=
  x^2 + w^2 = 1 ∧ y^2 + z^2 = 1 ∧ (1-x)^2 + (1-y)^2 + (z-w)^2 = 1

def pose (x y z w : ℝ) : Fin 5 → V :=
  ![!₂[0,0,0], !₂[1,0,0], !₂[1,y,z], !₂[x,1,w], !₂[0,1,0]]

def constraints : List (Constraint (Fin 5)) :=
  [.bond 1 0 (.exactly 1), .bond 2 1 (.exactly 1), .bond 2 3 (.exactly 1),
   .bond 3 4 (.exactly 1), .bond 4 0 (.exactly 1),
   .dot 1 0 4 (.exactly 0), .dot 0 1 2 (.exactly 0), .dot 0 4 3 (.exactly 0)]

theorem Valid.swap (h : Valid x y z w) : Valid y x w z :=
  ⟨h.2.1,h.1,by linarith only [h.2.2]⟩

theorem Valid.mirror (h : Valid x y z w) : Valid x y (-z) (-w) :=
  ⟨by simpa using h.1,by simpa using h.2.1,by linarith only [h.2.2]⟩

theorem Valid.closure (h : Valid x y z w) : x + y + z*w = 3/2 := by
  linarith only [h.1,h.2.1,h.2.2]

theorem Valid.positive (h : Valid x y z w) : 0 < x := by
  by_contra! hx
  have bound : (y + z*w)^2 ≤ 2 := by
    have e : (y + z*w)^2 + (y*w - z)^2 = 1 + w^2 := by
      linear_combination (1+w^2)*h.2.1
    linarith only [e,sq_nonneg (y*w - z),h.1,sq_nonneg x]
  have low : 3/2 ≤ y+z*w := by linarith only [h.closure,hx]
  linarith only [bound,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/2) low 2]

theorem Valid.nonplanar (h : Valid x y z w) : z ≠ 0 ∨ w ≠ 0 := by
  by_contra! e
  obtain ⟨rfl,rfl⟩ := e
  have xx : x = 1 := (sq_eq_sq₀ h.positive.le zero_le_one).mp (by simpa using h.1)
  have yy : y = 1 := (sq_eq_sq₀ h.swap.positive.le zero_le_one).mp (by simpa using h.2.1)
  linarith only [h.closure,xx,yy]

assert_kernel_only Valid.swap
assert_kernel_only Valid.mirror
assert_kernel_only Valid.closure
assert_kernel_only Valid.positive
assert_kernel_only Valid.nonplanar
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
