import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Three equiprobable preparations, three equiprobable binary tests.
Success means that the click agrees with equality of the two labels.
q is the Bloch vector of a subnormalised preparation of trace t. -/
noncomputable section
open scoped RealInnerProductSpace
namespace GaussianNoise.Game

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def click (t : ℝ) (q r : H) := (t + ⟪q,r⟫) / 2

def margin (t : ℝ) (q x y z : H) := click t q x - click t q y - click t q z

lemma row_bound (t : ℝ) (q x y z : H) (h : ‖q‖ ≤ t) (ht : t ≤ 1) :
    8 * margin t q x y z ≤ ‖x-y-z‖^2 := by
  have hp := norm_nonneg q
  have hq : ‖q‖^2 ≤ t := by nlinarith
  have s := sq_nonneg ‖q+q-(x-y-z)‖
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_self_eq_norm_sq, inner_add_left,
    inner_sub_right, inner_sub_right] at s
  unfold margin click
  linarith

lemma budget (x y z : H) (hx : ‖x‖^2 = 1) (hy : ‖y‖^2 = 1) (hz : ‖z‖^2 = 1) :
    ‖x-y-z‖^2 + ‖y-z-x‖^2 + ‖z-x-y‖^2 = 12 - ‖x+y+z‖^2 := by
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_sub_left, inner_add_left, hx, hy, hz]
  linarith [real_inner_comm x y, real_inner_comm x z, real_inner_comm y z]

theorem plane_ceiling (x y z a b c : H) (s t u : ℝ)
    (hx : ‖x‖^2 = 1) (hy : ‖y‖^2 = 1) (hz : ‖z‖^2 = 1)
    (ha : ‖a‖ ≤ s) (hs : s ≤ 1) (hb : ‖b‖ ≤ t) (ht : t ≤ 1)
    (hc : ‖c‖ ≤ u) (hu : u ≤ 1) :
    (6 + margin s a x y z + margin t b y z x + margin u c z x y) / 9 ≤ 5/6 := by
  linarith [row_bound s a x y z ha hs, row_bound t b y z x hb ht,
    row_bound u c z x y hc hu, budget x y z hx hy hz, sq_nonneg ‖x+y+z‖]

/-- The determinant criterion gives the length bound, with equality in rank one. -/
theorem bloch (a b c d : ℝ) (pos : b^2+c^2 ≤ a*d) :
    (2*b)^2 + (-2*c)^2 + (a-d)^2 ≤ (a+d)^2 ∧
    ((2*b)^2 + (-2*c)^2 + (a-d)^2 = (a+d)^2 ↔ b^2+c^2 = a*d) := by
  constructor
  · linarith
  · constructor <;> intro h <;> linarith

theorem born (a b c d e f g h : ℝ) (tr : e+h = 1) :
    a*e + d*h + 2*(b*f+c*g) =
    (a+d + ((2*b)*(2*f) + (-2*c)*(-2*g) + (a-d)*(e-h))) / 2 := by
  rw [show e = 1-h by linarith]
  ring

def win (matchRate mismatch : ℝ) := (3*matchRate + 6*(1-mismatch))/9

theorem product_game : win 1 (1/4) = 5/6 ∧ win 1 ((1/4)^2) = 23/24 ∧
    win 1 ((1/4)^2) - win 1 (1/4) = 1/8 := by
  norm_num [win]

theorem robustness {p r δ : ℝ} (h : p ≤ (1-r)*(5/6) + r + δ) :
    6 * (p-δ) - 5 ≤ r := by linarith

theorem rank_cost {p r δ Δ : ℝ} (h : p ≤ (1-r)*(5/6) + r + δ)
    (cost : (1/6) * r * (1/4) ≤ Δ) :
    (6 * (p-δ) - 5)/24 ≤ Δ := by linarith [robustness h]

#print axioms plane_ceiling
#print axioms bloch
#print axioms born
#print axioms product_game
#print axioms robustness
#print axioms rank_cost
end GaussianNoise.Game
