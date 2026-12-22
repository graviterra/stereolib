import TetraStereo.Combinatorics.FourLawSZFactor
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Rotation of a real four-site discrepancy. The arguments of a row can
be arbitrary linear combinations, including single rows. -/
namespace TetraStereo.Four.Rotate
noncomputable section
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

structure GramRows (W : Type*) [AddCommGroup W] [Module ℝ W] where
  R : W →ₗ[ℝ] ℝ
  S : W →ₗ[ℝ] ℝ
  I : W →ₗ[ℝ] ℝ
  J : W →ₗ[ℝ] ℝ
  L : ℝ
  pos : 0 < L

namespace GramRows
variable (A : GramRows W)
def diff := A.R - A.S
def total := A.R + A.S
def plus := A.I + A.J
def minus := A.I - A.J

def entry (u v : W) : ℝ :=
  (A.R u * A.R v + A.I u * A.I v - A.S u * A.S v - A.J u * A.J v) / A.L

theorem polar (u v : W) :
    2 * A.L * A.entry u v =
      A.diff u * A.total v + A.total u * A.diff v +
      A.plus u * A.minus v + A.minus u * A.plus v := by
  have h := A.pos.ne'
  simp only [diff,total,plus,minus,entry,LinearMap.sub_apply,LinearMap.add_apply]
  field_simp
  ring

theorem diagonal (u : W) (h : A.diff u = 0) :
    A.plus u * A.minus u = A.L * A.entry u u := by
  have e := A.polar u u
  rw [h] at e
  linear_combination - e / 2

variable {A B : GramRows W}

theorem two_factors (same : A.diff = B.diff)
    (table : ∀ u v, A.entry u v = B.entry u v)
    (nd : ∃ w, A.diff w ≠ 0) (hu : Live A.diff A.plus) (hv : Live A.diff A.minus) :
    AffinePair A.diff A.plus A.minus B.plus B.minus (B.L/A.L) ∨
    AffinePair A.diff A.minus A.plus B.plus B.minus (B.L/A.L) := by
  refine factor nd hu hv (div_ne_zero B.pos.ne' A.pos.ne') ?_
  intro w dw
  rw [B.diagonal w (same ▸ dw), A.diagonal w dw, table]
  have h := A.pos.ne'
  field_simp

/-- The mixed part also determines the transformation of the sum of real rows,
including on a row where both the real difference and one imaginary form vanish. -/
theorem total_law (same : A.diff = B.diff)
    (table : ∀ u v, A.entry u v = B.entry u v)
    (nd : ∃ w, A.diff w ≠ 0) {a b e f : ℝ}
    (scale : a * e = B.L / A.L)
    (u : ∀ w, B.plus w = a * A.plus w + b * A.diff w)
    (v : ∀ w, B.minus w = e * A.minus w + f * A.diff w) (w : W) :
    B.total w = a*e*A.total w - a*f*A.plus w - b*e*A.minus w - b*f*A.diff w := by
  let H (t : W) := B.total t - (a*e*A.total t - a*f*A.plus t -
    b*e*A.minus t - b*f*A.diff t)
  have eq (i j : W) : A.diff i * H j + H i * A.diff j = 0 := by
    have ha := A.polar i j
    have hb := B.polar i j
    rw [table] at ha
    rw [← same,u,u,v,v] at hb
    have sc := (eq_div_iff A.pos.ne').mp scale
    unfold H
    linear_combination a*e*ha - hb - 2 * B.entry i j * sc
  obtain ⟨t,dt⟩ := nd
  have ht : H t = 0 := by
    have h := eq t t
    have z : A.diff t * H t = 0 := by linear_combination h/2
    exact (mul_eq_zero.mp z).resolve_left dt
  apply sub_eq_zero.mp
  change H w = 0
  have h := eq t w
  rw [ht,zero_mul,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left dt

/-- A fixed equal triple has mixed entry given by a single affine function. -/
theorem equal_row {x : W} (re : A.S x = A.R x) (im : A.J x = A.I x) (w : W) :
    A.L * A.entry x w = A.R x * A.diff w + A.I x * A.minus w := by
  have h := A.pos.ne'
  simp only [entry,diff,minus,LinearMap.sub_apply,re,im]
  field_simp
  ring

end GramRows
assert_kernel_only GramRows.two_factors
assert_kernel_only GramRows.total_law
assert_kernel_only GramRows.equal_row
#print axioms GramRows.two_factors
end
end TetraStereo.Four.Rotate
