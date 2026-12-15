import TetraStereo.KernelOnly
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Certified projection of the ideal-ring radical basis

Real coordinates are measured in millionths of an angstrom. Integer approximations
are used only through the error theorem below. -/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial

noncomputable def u : ℝ := Real.sqrt 2
noncomputable def v : ℝ := Real.sqrt 3
noncomputable def h : ℝ := Real.sqrt (-10731 + 8604*u - 6816*v + 4764*(u*v))

theorem v_sq : v ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem root_bounds :
    1.414213562373095 ≤ u ∧ u ≤ 1.414213562373096 ∧
    1.732050807568877 ≤ v ∧ v ≤ 1.732050807568878 ∧
    2.449489742783178 ≤ u*v ∧ u*v ≤ 2.449489742783179 := by
  unfold u v
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | exact Real.le_sqrt_of_sq_le (by norm_num)
    | exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private theorem h_bounds : 36.06389220380 ≤ h ∧ h ≤ 36.06389220381 := by
  obtain ⟨a,b,c,d,e,f⟩ := root_bounds
  unfold h
  exact ⟨Real.le_sqrt_of_sq_le (by linarith),
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩⟩

private theorem basis :
    |1000000000*u - 1414213562| ≤ 1 ∧
    |1000000000*v - 1732050807| ≤ 1 ∧
    |1000000000*(u*v) - 2449489742| ≤ 1 ∧
    |1000000000*h - 36063892203| ≤ 1 ∧
    |1000000000*(h*u) - 51002045466| ≤ 1 ∧
    |1000000000*(h*v) - 62464493615| ≤ 1 ∧
    |1000000000*(h*(u*v)) - 88338134038| ≤ 1 := by
  obtain ⟨a,b,c,d,e,f⟩ := root_bounds
  obtain ⟨l,r⟩ := h_bounds
  have bounds {x y z : ℝ} (lo : x ≤ y) (hi : y ≤ z) (pos : 0 ≤ x) :
      36.06389220380*x ≤ h*y ∧ h*y ≤ 36.06389220381*z :=
    ⟨mul_le_mul l lo pos (by linarith), mul_le_mul r hi (by linarith) (by norm_num)⟩
  obtain ⟨au,bu⟩ := bounds a b (by norm_num)
  obtain ⟨av,bv⟩ := bounds c d (by norm_num)
  obtain ⟨aw,bw⟩ := bounds e f (by norm_num)
  simp only [abs_le]
  repeat' apply And.intro
  all_goals linarith

structure K where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  j : ℤ

noncomputable def value (x : K) : ℝ :=
  x.a + x.b*u + x.c*v + x.d*(u*v) + x.e*h + x.f*(h*u) + x.g*(h*v) + x.j*(h*(u*v))

def approxK (x : K) : ℤ :=
  x.a*1000000000 + x.b*1414213562 + x.c*1732050807 + x.d*2449489742 +
    x.e*36063892203 + x.f*51002045466 + x.g*62464493615 + x.j*88338134038

def cost (x : K) : ℤ := |x.b| + |x.c| + |x.d| + |x.e| + |x.f| + |x.g| + |x.j|

theorem error (x : K) : |1000000000 * value x - approxK x| ≤ (cost x : ℝ) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := basis
  have term (k : ℤ) {r : ℝ} (hr : |r| ≤ 1) :
      -|(k : ℝ)| ≤ (k : ℝ)*r ∧ (k : ℝ)*r ≤ |(k : ℝ)| := by
    rw [← abs_le,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hr
  unfold value approxK cost
  push_cast
  rw [abs_le]
  constructor <;> linarith only [term x.b a,term x.c b,term x.d c,term x.e d,
    term x.f e,term x.g f,term x.j g]

/-- The base coefficients have common denominator 30470400 in angstroms.
Every rotation of the integer code adds a factor of two to the denominator. -/
def scaleK (n : Nat) : ℤ := 30470400000 * 2^n

def fits (n : Nat) (x : K) (q : ℤ) : Bool :=
  decide (|approxK x - scaleK n * q| + cost x ≤ scaleK n)

theorem fits_sound {n : Nat} {x : K} {q : ℤ} {a : ℝ}
    (e : 1000000000 * value x = (scaleK n : ℝ) * a) (b : fits n x q = true) :
    |a - (q : ℝ)| ≤ 1 := by
  have m : |approxK x - scaleK n * q| + cost x ≤ scaleK n := of_decide_eq_true b
  have mc : |(approxK x : ℝ) - (scaleK n : ℝ) * q| + (cost x : ℝ) ≤ (scaleK n : ℝ) := by
    exact_mod_cast m
  have p : (0:ℝ) < scaleK n := by
    unfold scaleK
    push_cast
    positivity
  have t := error x
  rw [e] at t
  rw [abs_le] at t
  have hq := abs_le.mp (le_sub_iff_add_le.mpr mc)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ p
    linarith
  · apply le_of_mul_le_mul_left _ p
    linarith

assert_kernel_only fits_sound

end TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial
