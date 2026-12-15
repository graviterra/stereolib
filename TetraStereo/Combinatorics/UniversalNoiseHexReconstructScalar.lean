import TetraStereo.Combinatorics.UniversalNoiseHexCycle

/-!
# Exact coordinates from the two singular Gram conditions

The first two half-diagonals give a regular two-dimensional pivot. The
third can be completed above the resulting plane by a square root.
For a singular Gram matrix its height vanishes. Place the midpoints
along the normal axis. A zero first midpoint separation has a separate
formula to avoid dividing by zero.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
noncomputable section

def Feasible (q a b c : ℝ) : Prop :=
  let x := 2*(q+1)-b-c
  let y := 2*(q+1)-c-a
  let z := 2*(q+1)-a-b
  q ≤ 3 ∧ ((a=q+1 ∧ b=q+1 ∧ c=q+1) ∨
    (0<a ∧ 0<b ∧ 0<c ∧ 0≤x ∧ 0≤y ∧ 0≤z ∧
      a*b*c-(q-1)^2*(a+b+c)-2*(q-1)^3=0 ∧
      2*(x*y+y*z+z*x)=x^2+y^2+z^2))

namespace Build

def offset (x y z : ℝ) :=
  if z = 0 then Real.sqrt y else (z+y-x)/(2*Real.sqrt z)

theorem midpoint {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (area : 2*(x*y+y*z+z*x)=x^2+y^2+z^2) :
    let A := Real.sqrt z
    let B := offset x y z
    A^2 = z ∧ B^2 = y ∧ (A-B)^2 = x := by
  dsimp only
  refine ⟨Real.sq_sqrt hz,?_⟩
  by_cases z0 : z = 0
  · subst z
    have e : x = y := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [area] : (x-y)^2 = 0))
    simp [offset,Real.sq_sqrt hy,e]
  have na : 2*Real.sqrt z ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (lt_of_le_of_ne hz (Ne.symm z0))).ne'
  have g : offset x y z * (2*Real.sqrt z) = z+y-x := by
    rw [offset,if_neg z0,div_mul_cancel₀ _ na]
  have h : offset x y z ^ 2 = y := by
    apply mul_right_cancel₀ (pow_ne_zero 2 na)
    rw [← mul_pow,g,mul_pow,Real.sq_sqrt hz]
    linarith only [area]
  exact ⟨h,by linarith only [g,h,Real.sq_sqrt hz]⟩

structure Diag where
  r : ℝ
  p : ℝ
  s : ℝ
  t : ℝ
  h : ℝ

def diag (q a b c : ℝ) : Diag :=
  let r := Real.sqrt a
  let p := (1-q)/r
  let s := Real.sqrt (b-p^2)
  let t := (1-q-p^2)/s
  ⟨r,p,s,t,Real.sqrt (c-p^2-t^2)⟩

structure Fits (q a b c : ℝ) (g : Diag) : Prop where
  first : g.r^2 = a
  second : g.p^2+g.s^2 = b
  third : g.p^2+g.t^2+g.h^2 = c
  first_dot : g.r*g.p = 1-q
  last_dot : g.p^2 + g.s*g.t = 1-q

variable {q a b c : ℝ}

theorem determinant {r p s t : ℝ} (ra : r^2 = a) (sb : p^2+s^2 = b)
    (rp : r*p = 1-q) (st : p^2+s*t = 1-q) :
    a*b*c-(q-1)^2*(a+b+c)-2*(q-1)^3 = (r*s)^2*(c-p^2-t^2) := by
  have eq : q-1 = -(r*p) := by linarith only [rp]
  rw [eq,← ra,← sb]
  have e : s*t = r*p-p^2 := by linarith only [rp,st]
  linear_combination r^2 * (congrArg (fun x : ℝ => x^2) e)

theorem diagonal (ha : 0 < a) (minor : (q-1)^2 < a*b)
    (hg : 0 ≤ a*b*c-(q-1)^2*(a+b+c)-2*(q-1)^3) :
    Fits q a b c (diag q a b c) ∧
    (a*b*c-(q-1)^2*(a+b+c)-2*(q-1)^3=0 → (diag q a b c).h = 0) := by
  let r := Real.sqrt a
  let p := (1-q)/r
  let s := Real.sqrt (b-p^2)
  let t := (1-q-p^2)/s
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have ra : r^2 = a := Real.sq_sqrt ha.le
  have rp : r*p = 1-q := mul_div_cancel₀ _ hr.ne'
  have pos : 0 < b-p^2 := by
    have m : 0 < r^2 * (b-p^2) := by
      rw [mul_sub,← mul_pow,rp,ra]
      linarith only [minor]
    exact pos_of_mul_pos_right m (sq_nonneg _)
  have hs : 0 < s := Real.sqrt_pos.mpr pos
  have sb : p^2+s^2 = b := by
    dsimp only [s]
    rw [Real.sq_sqrt pos.le]
    ring
  have st : p^2+s*t = 1-q := by
    dsimp only [t]
    rw [mul_div_cancel₀ _ hs.ne']
    ring
  have e := determinant (c := c) ra sb rp st
  have k : 0 < (r*s)^2 := pow_pos (mul_pos hr hs) _
  have z : 0 ≤ c-p^2-t^2 := nonneg_of_mul_nonneg_right (e ▸ hg) k
  refine ⟨⟨ra,sb,?_,rp,st⟩,?_⟩
  · change p^2+t^2+Real.sqrt (c-p^2-t^2)^2 = c
    rw [Real.sq_sqrt z]
    ring
  intro zero
  have v := (mul_eq_zero.mp (e.symm.trans zero)).resolve_left k.ne'
  change Real.sqrt (c-p^2-t^2) = 0
  rw [v,Real.sqrt_zero]

theorem strict_minor (lo : 1 < q) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (eq : a*b*c-(q-1)^2*(a+b+c)-2*(q-1)^3=0) : (q-1)^2 < a*b := by
  have k := sub_pos.mpr lo
  have e : 0 < (a*b-(q-1)^2)*c := by
    have pc : 0 < (q-1)^2*(a+b)+2*(q-1)^3 := by positivity
    linarith only [pc,eq]
  exact sub_pos.mp (pos_of_mul_pos_left e hc.le)

assert_kernel_only midpoint
assert_kernel_only determinant
assert_kernel_only diagonal
assert_kernel_only strict_minor
end Build
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
