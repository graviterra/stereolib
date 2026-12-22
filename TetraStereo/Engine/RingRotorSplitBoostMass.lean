import TetraStereo.Engine.RingRotorSplitBoostComposition

/-! # Mass-weighted translation in a fixed unit direction -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Missing Missing.OU Split

open Launch.FiniteShift

structure Cluster (I J : Type) [Fintype J] where
  m : I → ℝ
  mass_pos : ∀ i, 0 < m i
  u : J → ℝ
  unit : ∑ j, u j ^ 2 = 1

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (C : Cluster I J)

namespace Cluster

def M := ∑ i, C.m i

theorem Mpos : 0 < C.M := Finset.sum_pos (fun i _ => C.mass_pos i) Finset.univ_nonempty

/-- Entries of z are physical positions multiplied by the square root of mass. -/
def com (z : I × J → ℝ) (j : J) :=
  (∑ i, Real.sqrt (C.m i) * z (i,j)) / C.M

def read (y : J → ℝ) := Real.sqrt C.M * ∑ j, C.u j * y j

def axis (p : I × J) := Real.sqrt (C.m p.1) / Real.sqrt C.M * C.u p.2

def relative (z : I × J → ℝ) (p : I × J) :=
  z p / Real.sqrt (C.m p.1) - C.com z p.2

def shift (z : I × J → ℝ) (s : ℝ) (p : I × J) := z p + C.axis p * s

omit [Nonempty I] in
@[fun_prop] theorem measurable_com : Measurable C.com := by unfold com; fun_prop

omit [Nonempty I] in
@[fun_prop] theorem measurable_read : Measurable C.read := by unfold read; fun_prop

omit [Nonempty I] in
@[fun_prop] theorem measurable_relative : Measurable C.relative := by
  unfold relative com
  fun_prop

theorem unit_axis : energy C.axis = 1 := by
  rw [energy,Fintype.sum_prod_type]
  simp only [axis,mul_pow,div_pow,Real.sq_sqrt C.Mpos.le,
    ← Finset.mul_sum,C.unit,mul_one]
  simp_rw [Real.sq_sqrt (C.mass_pos _).le]
  rw [← Finset.sum_div]
  exact div_self C.Mpos.ne'

theorem projection (z : I × J → ℝ) : C.read (C.com z) = score C.axis z := by
  rw [read,score,Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [com,← mul_div_assoc,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm := C.Mpos
  have hs := Real.sqrt_pos.mpr hm
  unfold axis
  dsimp only
  field_simp
  rw [Real.sq_sqrt hm.le]
  ring

assert_kernel_only projection
assert_kernel_only unit_axis

end Cluster

end TetraStereo.Engine.RingSaddle.Boost
