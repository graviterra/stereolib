import TetraStereo.Combinatorics.UniversalMolClarSixFrameGeneral
import Mathlib.Algebra.Polynomial.Eval.Subring

/-! # Polynomial dependence and algebraic coordinates in finite closures
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Complex
variable {S : Finset ℂ} {P : ℂ[X]} {z : ℂ}

theorem algebra_over (e : z ∈ rational S) : Over S z :=
  isAlgebraic_algebraMap (A := ℂ) (⟨z,e⟩ : rational S)

theorem algebra_gen (e : z ∈ S) : z ∈ rational S :=
  Algebra.subset_adjoin e

theorem coefficients_eval (p : ∀ j, P.coeff j ∈ rational S) (h : z ∈ rational S) :
    P.eval z ∈ rational S := by
  rw [eval_eq_sum_range]
  exact (rational S).sum_mem fun i _ => (rational S).mul_mem (p i) ((rational S).pow_mem h i)

theorem algebra_root (p : ∀ j, P.coeff j ∈ rational S) (m : P ≠ 0)
    (h : P.eval z = 0) : Over S z := by
  let f := algebraMap (rational S) ℂ
  have s : P ∈ (mapRingHom f).rangeS :=
    (Polynomial.mem_map_rangeS f).mpr fun j => ⟨⟨_,p j⟩,rfl⟩
  obtain ⟨Q,q⟩ := s
  change Q.map f = P at q
  refine ⟨Q,fun e => m (by rw [←q,e,Polynomial.map_zero]),?_⟩
  rw [aeval_def,←eval_map]
  exact (congrArg (Polynomial.eval z) q).trans h

theorem imag_over (S : Finset ℂ) : Over S I := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  exact algebra_over ((rational S).neg_mem (rational S).one_mem)

theorem half_over (S : Finset ℂ) : Over S (1/2) := by
  apply algebra_over
  simpa using (rational S).algebraMap_mem (1/2 : ℚ)

theorem coordinate_over (u : Over S z) (v : Over S (conj z)) :
    Over S (z.re : ℂ) ∧ Over S (z.im : ℂ) := by
  have e : (z.re : ℂ) = (z + conj z) * (1/2) := by
    apply Complex.ext <;> simp; ring
  have q : (z.im : ℂ) = (conj z - z) * I * (1/2) := by
    apply Complex.ext <;> simp; ring
  rw [e,q]
  exact ⟨(IsAlgebraic.add u v).mul (half_over S),
    ((IsAlgebraic.sub v u).mul (imag_over S)).mul (half_over S)⟩

assert_kernel_only algebra_root
assert_kernel_only coordinate_over
end
end TetraStereo.Clar.Six.Frame
