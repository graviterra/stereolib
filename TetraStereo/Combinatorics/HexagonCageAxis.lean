import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.Tactic.FinCases

/-!
# Exact coordinates for propagating six-rings

Rational coordinates count units of one over the square root of three.
An axis system is allowed either orientation. Its common Gram matrix
lets us test distances and indexed signs before choosing a spatial pose.
-/

namespace TetraStereo.Combinatorics.HexagonCage

open HexagonStrip
open scoped InnerProductSpace

abbrev P := ℚ × ℚ × ℚ

def qa : P := (1,1,1)
def qb : P := (1,-1,-1)
def qc : P := (-1,1,-1)

def dot (p q : P) : ℚ := (p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2)/3

def volume (p q r : P) : ℚ :=
  p.1 * (q.2.1*r.2.2 - q.2.2*r.2.1) +
  p.2.1 * (q.2.2*r.1 - q.1*r.2.2) +
  p.2.2 * (q.1*r.2.1 - q.2.1*r.1)

structure Axes where
  x : V
  y : V
  z : V
  xx : ⟪x,x⟫_ℝ = 1/3
  yy : ⟪y,y⟫_ℝ = 1/3
  zz : ⟪z,z⟫_ℝ = 1/3
  xy : ⟪x,y⟫_ℝ = 0
  xz : ⟪x,z⟫_ℝ = 0
  yz : ⟪y,z⟫_ℝ = 0

noncomputable section
variable (e : Axes)

def Axes.act (p : P) : V :=
  (p.1 : ℝ) • e.x + (p.2.1 : ℝ) • e.y + (p.2.2 : ℝ) • e.z

@[simp] theorem Axes.act_zero : e.act 0 = 0 := by simp [act]

theorem Axes.act_add (p q : P) : e.act (p+q) = e.act p + e.act q := by
  simp [act, add_smul]
  abel

theorem Axes.act_sub (p q : P) : e.act (p-q) = e.act p - e.act q := by
  simp [act, sub_smul]
  abel

theorem Axes.act_neg (p : P) : e.act (-p) = -e.act p := by simp [act, add_comm]

theorem Axes.act_smul (r : ℚ) (p : P) : e.act (r • p) = (r : ℝ) • e.act p := by
  simp [act, smul_add, mul_smul]

theorem Axes.act_dot (p q : P) : ⟪e.act p, e.act q⟫_ℝ = (dot p q : ℝ) := by
  have yx := (real_inner_comm e.x e.y).trans e.xy
  have zx := (real_inner_comm e.x e.z).trans e.xz
  have zy := (real_inner_comm e.y e.z).trans e.yz
  simp only [act, dot, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    e.xx,e.yy,e.zz,e.xy,e.xz,e.yz,yx,zx,zy]
  simp
  ring

theorem Axes.act_sq (p : P) : ‖e.act p‖^2 = (dot p p : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, act_dot]

theorem Axes.injective : Function.Injective e.act := by
  intro p q h
  have h0 := e.act_sq (p-q)
  rw [act_sub,h,sub_self,norm_zero] at h0
  have h1 : dot (p-q) (p-q) = 0 := by exact_mod_cast (show ((dot (p-q) (p-q)) : ℝ) = 0 by linarith)
  simp [dot] at h1
  apply Prod.ext
  · nlinarith [sq_nonneg (p.2.1-q.2.1),sq_nonneg (p.2.2-q.2.2)]
  apply Prod.ext
  · nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2.2-q.2.2)]
  nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2.1-q.2.1)]

theorem Axes.act_det (p q r : P) :
    det (e.act p) (e.act q) (e.act r) = det e.x e.y e.z * (volume p q r : ℝ) := by
  simp [det, act, volume]
  ring

private theorem ip (a b : V) :
    ⟪a,b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem gram (a b c : V) :
    det a b c ^ 2 =
    ⟪a,a⟫_ℝ * ⟪b,b⟫_ℝ * ⟪c,c⟫_ℝ + 2*⟪a,b⟫_ℝ * ⟪a,c⟫_ℝ * ⟪b,c⟫_ℝ -
    ⟪a,a⟫_ℝ * ⟪b,c⟫_ℝ^2 - ⟪b,b⟫_ℝ * ⟪a,c⟫_ℝ^2 - ⟪c,c⟫_ℝ * ⟪a,b⟫_ℝ^2 := by
  simp only [ip,det]
  ring

theorem Axes.nonzero : det e.x e.y e.z ≠ 0 := by
  have h := gram e.x e.y e.z
  rw [e.xx,e.yy,e.zz,e.xy,e.xz,e.yz] at h
  intro hz
  rw [hz] at h
  norm_num at h

def Axes.positive : Bool := decide (0 < det e.x e.y e.z)

theorem Axes.sign (p q r : P) :
    (0 < det (e.act p) (e.act q) (e.act r)) ↔
      (if e.positive then 0 < volume p q r else volume p q r < 0) := by
  rw [e.act_det]
  rcases e.nonzero.lt_or_gt with h|h
  · simp [positive,mul_pos_iff, h, not_lt.mpr h.le]
  · simp [positive,h]

theorem exists_axes (b : Bool) : ∃ f : Axes, f.positive = b := by
  let s := Real.sqrt (1/3)
  have hs : s^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  let t := if b then s else -s
  have ht : t^2 = 1/3 := by unfold t; split <;> simpa using hs
  let f : Axes := ⟨!₂[t,0,0],!₂[0,s,0],!₂[0,0,s],
    by rw [ip]; simp [← pow_two,ht], by rw [ip]; simp [← pow_two,hs], by rw [ip]; simp [← pow_two,hs],
    by simp [ip],by simp [ip],by simp [ip]⟩
  refine ⟨f,?_⟩
  cases b <;> simp [Axes.positive,det,f,t] <;> nlinarith [mul_pos hp (mul_pos hp hp)]

assert_kernel_only Axes.act_dot
assert_kernel_only Axes.injective
assert_kernel_only Axes.sign
assert_kernel_only exists_axes

end
end TetraStereo.Combinatorics.HexagonCage
