import TetraStereo.Gaussian.ScalarDyadic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Graviterra — lifting a dyadic integer polynomial at a finite depth

A nonzero leading coefficient has a nonzero residue at some depth k.
At every depth N ≥ k the integer lifts of the coefficients preserve the
degree exactly. Evaluation commutes with taking these representatives
when the two coefficient actions agree at this depth.
-/

noncomputable section
namespace Graviterra.Shear.DyadicLift
open Dyadic Polynomial

def repr (N : ℕ) (a : Int2) : ℤ := (ev N a).val

def truncate (N : ℕ) (p : Int2[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (repr N (p.coeff i)) * X ^ i

lemma repr_ne_zero {k N : ℕ} {a : Int2} (h : ev k a ≠ 0) (le : k ≤ N) :
    repr N a ≠ 0 := by
  apply Int.natCast_ne_zero.mpr
  intro e
  apply h
  rw [← lift_val le a, e, Nat.cast_zero]

lemma coeff_truncate (N : ℕ) (p : Int2[X]) (i : ℕ) :
    (truncate N p).coeff i = repr N (p.coeff i) := by
  rw [truncate, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : i ≤ p.natDegree
  · simp [h]
  have e := coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)
  simp [h,e,repr]

lemma degree {k N : ℕ} {p : Int2[X]} (h : ev k p.leadingCoeff ≠ 0) (le : k ≤ N) :
    (truncate N p).natDegree = p.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_truncate,coeff_eq_zero_of_natDegree_lt hi]
    simp [repr]
  rw [coeff_truncate,coeff_natDegree]
  exact repr_ne_zero h le

lemma leading {k N : ℕ} {p : Int2[X]} (h : ev k p.leadingCoeff ≠ 0) (le : k ≤ N) :
    (truncate N p).leadingCoeff = repr N p.leadingCoeff := by
  rw [← coeff_natDegree,degree h le,coeff_truncate,coeff_natDegree]

lemma evaluation {A : Type*} [Ring A] (N : ℕ) (f : Int2[X] →+* A) (g : ℤ[X] →+* A)
    (hc : ∀ a, f (C a) = g (C (repr N a))) (hx : f X = g X) (p : Int2[X]) :
    f p = g (truncate N p) := by
  have h := congrArg f p.as_sum_range_C_mul_X_pow
  simp only [map_sum,map_mul,hc,hx,map_pow] at h
  simpa only [truncate,map_sum,map_mul,map_pow] using h

#print axioms coeff_truncate
#print axioms degree
#print axioms leading
#print axioms evaluation

end Graviterra.Shear.DyadicLift
end
