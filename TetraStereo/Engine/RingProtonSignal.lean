import TetraStereo.Engine.RingGeometryScreen
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Comparing inverse-sixth channels from integer coordinates
The unit for a distance is one millionth of an angstrom. Signals are
10^6 times the inverse sixth power of distance in angstroms. An absolute
slope comparison uses common units. No noise law is built into the model.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingProtonSignal
open RingGeometryScreen

def get (g : Geometry) (i : Nat) := g.getD i (0,0,0)
def d2 (g : Geometry) (i j : Nat) := dist2 (get g i) (get g j)
def diff (p q : Point) : Point := (p.1-q.1, p.2.1-q.2.1, p.2.2-q.2.2)
def triple (p q r : Point) : Int :=
  p.1 * (q.2.1 * r.2.2 - q.2.2 * r.2.1) -
  p.2.1 * (q.1 * r.2.2 - q.2.2 * r.1) +
  p.2.2 * (q.1 * r.2.1 - q.2.1 * r.1)
def vol (g : Geometry) (i j k o : Nat) :=
  let ray := fun a => diff (get g a) (get g o)
  triple (ray i) (ray j) (ray k)

def rate (sq : Nat) : ℚ := 10^42 / (sq : ℚ)^3
def signal (g : Geometry) (i j : Nat) := rate (d2 g i j)

noncomputable def mix (a b p : ℝ) := (1-p)*a + p*b

theorem gain (a b c d k p q : ℝ) (s : k * (c-d) < b-a) (lt : p < q) :
    k * (mix c d p - mix c d q) < mix a b q - mix a b p := by
  unfold mix
  linarith only [mul_lt_mul_of_pos_right s (sub_pos.mpr lt)]

theorem two_rates (a b c d : ℝ) (ha : a < b) (hc : d < c)
    (hd : 0 < d) (hb : b < d) (p : ℝ) (hu : p ≤ 1) :
    0 < mix c d p ∧ mix a b p < mix c d p := by
  unfold mix
  constructor
  · linarith only [hd, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hc.le)]
  · linarith only [hb, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hc.le),
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha.le)]

/-- Population dependence of the ratio when the reference also moves. -/
theorem ratio_increases (a b c d p q : ℝ) (ha : 0 < a)
    (hab : a < b) (hcd : d < c) (hd : 0 < d)
    (hpq : p < q) (hq : q ≤ 1) :
    mix a b p / mix c d p < mix a b q / mix c d q := by
  have pos (t : ℝ) (h : t ≤ 1) : 0 < mix c d t := by
    unfold mix
    linarith only [hd, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hcd.le)]
  apply (div_lt_div_iff₀ (pos p (hpq.le.trans hq)) (pos q hq)).mpr
  have slope : 0 < b*c-a*d :=
    sub_pos.mpr ((mul_lt_mul_of_pos_left hcd ha).trans
      (mul_lt_mul_of_pos_right hab (hd.trans hcd)))
  unfold mix
  linarith only [mul_pos slope (sub_pos.mpr hpq)]

assert_kernel_only gain
assert_kernel_only two_rates
assert_kernel_only ratio_increases
end TetraStereo.Engine.RingProtonSignal
