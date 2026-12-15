import TetraStereo.KernelOnly
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The radial equation of a five-site linkage

In half-angle coordinates the closing constraint on a ray is
A r⁴ + B r² = k. For 0 < k < 4 the unique positive solution
varies continuously even across either coordinate axis.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
noncomputable section
open Set

abbrev Ray := ℝ × ℝ

def quart (k : ℝ) (p : Ray) := (8-k) * (p.1*p.2)^2
def quad (k : ℝ) (p : Ray) := (4-k)*(p.1^2+p.2^2) - 8*p.1*p.2
def divisor (k : ℝ) (p : Ray) := Real.sqrt (quad k p ^ 2 + 4 * k * quart k p) + quad k p
def factor (k : ℝ) (p : Ray) := Real.sqrt (2*k / divisor k p)
def stretch (k : ℝ) (p : Ray) : Ray := factor k p • p
def curve (k : ℝ) := {p : Ray | quart k p + quad k p = k}

variable {k : ℝ} {p : Ray}

theorem quart_nonneg (h : k < 4) (p : Ray) : 0 ≤ quart k p :=
  mul_nonneg (by linarith) (sq_nonneg _)

theorem divisor_pos (lo : 0 < k) (hi : k < 4) (hp : p ≠ 0) : 0 < divisor k p := by
  unfold divisor
  by_cases hz : p.1*p.2 = 0
  · have hn : 0 < p.1^2+p.2^2 := by
      by_cases a : p.1 = 0
      · have b : p.2 ≠ 0 := fun b => hp (Prod.ext a b)
        positivity
      positivity
    have b : 0 < quad k p := by
      unfold quad
      rw [mul_assoc,hz,mul_zero,sub_zero]
      exact mul_pos (by linarith) hn
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) b
  have a : 0 < quart k p := mul_pos (by linarith) (sq_pos_of_ne_zero hz)
  have t := Real.sq_sqrt (show 0 ≤ quad k p ^ 2 + 4*k*quart k p by positivity)
  have s := Real.sqrt_nonneg (quad k p ^ 2 + 4*k*quart k p)
  nlinarith [show 0 < 4*k*quart k p by positivity]

theorem factor_pos (lo : 0 < k) (hi : k < 4) (hp : p ≠ 0) : 0 < factor k p :=
  Real.sqrt_pos.mpr (div_pos (by positivity) (divisor_pos lo hi hp))

theorem curve_smul (k r : ℝ) (p : Ray) :
    r • p ∈ curve k ↔ quart k p * (r^2)^2 + quad k p * r^2 = k := by
  change quart k (r • p) + quad k (r • p) = k ↔ _
  unfold quart quad
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring_nf

theorem stretch_mem (lo : 0 < k) (hi : k < 4) (hp : p ≠ 0) :
    stretch k p ∈ curve k := by
  have a := quart_nonneg hi p
  have hd := divisor_pos lo hi hp
  have e : divisor k p ^ 2 = 2 * quad k p * divisor k p + 4*k*quart k p := by
    unfold divisor
    nlinarith [Real.sq_sqrt (show 0 ≤ quad k p ^ 2 + 4*k*quart k p by positivity)]
  rw [stretch,curve_smul,factor,Real.sq_sqrt (by positivity)]
  field_simp
  linear_combination -e

theorem unique_radius (lo : 0 < k) (hi : k < 4) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (a : r • p ∈ curve k) (b : s • p ∈ curve k) : r = s := by
  rw [curve_smul] at a b
  have e : (r^2-s^2)*(quart k p * r^2 * s^2 + k) = 0 := by
    linear_combination s^2 * a - r^2 * b
  have h := quart_nonneg hi p
  have t := (mul_eq_zero.mp e).resolve_right (by positivity)
  nlinarith

theorem curve_ne (lo : 0 < k) (hp : p ∈ curve k) : p ≠ 0 := by
  rintro rfl
  simp [curve,quart,quad] at hp
  linarith

theorem stretch_on_curve (lo : 0 < k) (hi : k < 4) (h : p ∈ curve k) :
    stretch k p = p := by
  have hp := curve_ne lo h
  have e := unique_radius lo hi (factor_pos lo hi hp) zero_lt_one
    (stretch_mem lo hi hp) (by simpa)
  rw [stretch,e,one_smul]

theorem stretch_cont (lo : 0 < k) (hi : k < 4) :
    ContinuousOn (stretch k) ({0}ᶜ : Set Ray) := by
  have hd : Continuous (divisor k) := by unfold divisor quad quart; fun_prop
  exact (ContinuousOn.sqrt (continuousOn_const.div hd.continuousOn
    (fun _ h => (divisor_pos lo hi h).ne'))).smul continuousOn_id

assert_kernel_only quart_nonneg
assert_kernel_only divisor_pos
assert_kernel_only factor_pos
assert_kernel_only curve_smul
assert_kernel_only stretch_mem
assert_kernel_only unique_radius
assert_kernel_only curve_ne
assert_kernel_only stretch_on_curve
assert_kernel_only stretch_cont
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
