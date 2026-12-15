import TetraStereo.Combinatorics.UniversalPackingCritical

/-!
# Elimination in the two transverse Gram equations

The first determinant comes from the bridge and the two outer sites
it touches. The second equation expresses collinearity of the transverse
displacements on one side. Both are necessary in the contact pattern.
-/
namespace TetraStereo.Combinatorics.Universal.Packing.Critical
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def spanSq (w : ℝ) := (3*w+16)/6
def residual (w t : ℝ) := t-(t+w)^2/(4*spanSq w)
def coupling (w t : ℝ) := (1+w)*(t+w)/(4*spanSq w)-w
def touch (w t : ℝ) := (t-w)/4
def radiusSq (w : ℝ) := 1-spanSq w/4

/-- Symmetric 3 × 3 determinant, diagonal first. -/
def gram (a b c f g h : ℝ) := a*b*c + 2*f*g*h - a*h^2 - b*g^2 - c*f^2

def bridgeDet (w t : ℝ) :=
  gram (residual w 1) (residual w t) (radiusSq w)
    (coupling w t) (touch w 1) (touch w t)

def sideEq (w t : ℝ) :=
  residual w 1 * (coupling w t)^2 - (coupling w 1)^2 * residual w t

variable {w t : ℝ}

theorem span_eq (w : ℝ) : spanSq w = 8/3+w/2 := by unfold spanSq; ring

theorem span_pos (hw : 0 ≤ w) : 0 < spanSq w := by unfold spanSq; positivity

set_option maxHeartbeats 1000000 in
theorem bridge_factor (hw : 0 ≤ w) (t : ℝ) :
    bridgeDet w t = -(t-w^2)*(27*t-92)/(24*(3*w+16)) := by
  unfold bridgeDet gram residual coupling touch radiusSq spanSq
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem side_factor (hw : 0 ≤ w) :
    sideEq w (92/27) = 65*quartic w/(972*(3*w+16)^2) := by
  unfold sideEq residual coupling spanSq quartic
  field_simp
  ring

theorem bridge_iff (hw : 0 ≤ w) (ht : w^2 < t) : bridgeDet w t = 0 ↔ t = 92/27 := by
  rw [bridge_factor hw,div_eq_zero_iff,mul_eq_zero]
  have n : 24*(3*w+16) ≠ 0 := by positivity
  have e : -(t-w^2) ≠ 0 := neg_ne_zero.mpr (sub_pos.mpr ht).ne'
  simp only [n,e,false_or,or_false]
  constructor <;> intro h <;> linarith

theorem solve (hw : w ∈ Set.Icc (0:ℝ) 1) (ht : w^2 < t) :
    bridgeDet w t = 0 ∧ sideEq w t = 0 ↔ t = 92/27 ∧ w = width := by
  rw [bridge_iff hw.1 ht]
  apply and_congr_right
  intro h
  subst t
  have h0 := hw.1
  have n : 972*(3*w+16)^2 ≠ 0 := by positivity
  rw [side_factor h0,div_eq_zero_iff,mul_eq_zero,root_iff hw]
  norm_num [n]

assert_kernel_only span_eq
assert_kernel_only span_pos
assert_kernel_only bridge_factor
assert_kernel_only side_factor
assert_kernel_only bridge_iff
assert_kernel_only solve
end
end TetraStereo.Combinatorics.Universal.Packing.Critical
