import TetraStereo.Combinatorics.UniversalMolClarSixDoublePatch
import Mathlib.FieldTheory.Differential.Basic

/-! # The quotient rule for a transcendental generator
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial

variable (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E]

def Slope (x z d : E) : Prop :=
  ∃ p q : K[X], aeval x q ≠ 0 ∧ aeval x p = z * aeval x q ∧
    aeval x (derivative p) = d * aeval x q + z * aeval x (derivative q)

theorem constant (x : E) (z : K) : Slope K x (algebraMap K E z) 0 :=
  ⟨C z,1,by simp,by simp,by simp⟩

theorem variable_slope (x : E) : Slope K x x 1 := ⟨X,1,by simp,by simp,by simp⟩

variable {K} {x z w d e : E}

theorem Slope.unique (t : Transcendental K x) (a : Slope K x z d)
    (b : Slope K x z e) : d = e := by
  obtain ⟨p,q,h,u,v⟩ := a
  obtain ⟨r,s,k,m,n⟩ := b
  have f : p * s = r * q := by
    apply transcendental_iff_injective.mp t
    rw [map_mul,map_mul,u,m]
    ring
  have j := congrArg (fun P : K[X] => aeval x (derivative P)) f
  simp only [derivative_mul,map_add,map_mul,u,v,m,n] at j
  apply mul_right_cancel₀ (mul_ne_zero h k)
  linear_combination j

theorem Slope.add (a : Slope K x z d) (b : Slope K x w e) :
    Slope K x (z+w) (d+e) := by
  obtain ⟨p,q,h,u,v⟩ := a
  obtain ⟨r,s,k,m,n⟩ := b
  refine ⟨p*s+r*q,q*s,by rw [map_mul];exact mul_ne_zero h k,?_,?_⟩
  · simp only [map_add,map_mul,u,m]
    ring
  simp only [derivative_mul,map_add,map_mul,u,v,m,n]
  ring

theorem Slope.mul (a : Slope K x z d) (b : Slope K x w e) :
    Slope K x (z*w) (z*e+w*d) := by
  obtain ⟨p,q,h,u,v⟩ := a
  obtain ⟨r,s,k,m,n⟩ := b
  refine ⟨p*r,q*s,by rw [map_mul];exact mul_ne_zero h k,?_,?_⟩
  · simp only [map_mul,u,m]
    ring
  simp only [derivative_mul,map_add,map_mul,u,v,m,n]
  ring

assert_kernel_only Slope.unique
assert_kernel_only Slope.mul
end
end TetraStereo.Clar.Six.Rank
