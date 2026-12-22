import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Graviterra — adjoining a finite extension inside the arithmetic graph ring

Unital matrix units commute with a given coefficient representation.
We extend the representation to every algebra with a finite free basis of
that size. Any operator commuting with the coefficients and these units
still commutes with the whole extension. The required source of matrix
units is constructed in FULL-BLOCK-LIFT.md.
-/

noncomputable section
namespace Graviterra.ScalarMatrices

open Finset

variable {R A ι : Type*} [CommRing R] [Ring A] [Fintype ι] [DecidableEq ι]
  (f : R →+* A)

structure System (ι : Type*) [Fintype ι] [DecidableEq ι] where
  e : ι → ι → A
  prod : ∀ i j k l, e i j * e k l = if j = k then e i l else 0
  unit : ∑ i, e i i = 1
  central : ∀ x i j, e i j * f x = f x * e i j

variable (E : System f ι)

def act (M : Matrix ι ι R) := ∑ i, ∑ j, f (M i j) * E.e i j

theorem scalar (x : R) :
    act f E (Matrix.diagonal fun _ => x) = f x := by
  unfold act
  simp only [Matrix.diagonal_apply, apply_ite f, map_zero, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true, ← mul_sum, E.unit, mul_one]

theorem product (M N : Matrix ι ι R) :
    act f E (M * N) = act f E M * act f E N := by
  have block (i j k l : ι) :
      f (M i j) * E.e i j * (f (N k l) * E.e k l) =
        if j = k then f (M i j * N k l) * E.e i l else 0 := by
    rw [← mul_assoc, mul_assoc (f (M i j)), E.central, ← mul_assoc, mul_assoc,
      E.prod, mul_ite, mul_zero, map_mul]
  unfold act
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  simp only [mul_sum, block, Matrix.mul_apply, map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  symm
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]

def matrixMap : Matrix ι ι R →+* A where
  toFun := act f E
  map_zero' := by simp [act]
  map_one' := by
    change act f E (Matrix.diagonal fun _ => (1 : R)) = _
    rw [scalar, map_one]
  map_add' M N := by simp [act, add_mul, sum_add_distrib]
  map_mul' := product f E

variable {L : Type*} [Ring L] [Algebra R L] (b : Module.Basis ι R L)

def extend : L →+* A :=
  (matrixMap f E).comp (Algebra.leftMulMatrix b).toRingHom

theorem extends_base (x : R) :
    extend f E b (algebraMap R L x) = f x := by
  change act f E (Algebra.leftMulMatrix b (algebraMap R L x)) = _
  rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
  exact scalar f E x

theorem unused (a : A) (base : ∀ x, f x * a = a * f x)
    (fresh : ∀ i j, E.e i j * a = a * E.e i j) (x : L) :
    extend f E b x * a = a * extend f E b x := by
  change act f E (Algebra.leftMulMatrix b x) * a = a * act f E (Algebra.leftMulMatrix b x)
  unfold act
  simp only [sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_assoc, fresh, ← mul_assoc, base, mul_assoc]

theorem inside (P : Subring A) (base : ∀ x, f x ∈ P)
    (units : ∀ i j, E.e i j ∈ P) (x : L) : extend f E b x ∈ P := by
  change act f E (Algebra.leftMulMatrix b x) ∈ P
  exact P.sum_mem fun _ _ => P.sum_mem fun _ _ => P.mul_mem (base _) (units _ _)

#print axioms product
#print axioms extends_base
#print axioms unused
#print axioms inside

end Graviterra.ScalarMatrices
end
