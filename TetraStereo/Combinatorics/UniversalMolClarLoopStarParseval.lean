import TetraStereo.Combinatorics.UniversalMolClarLoopStarQuantized

/-! # Pauli completeness for two transition amplitudes

Summing a product of transitions over all Pauli words exchanges the
two ket arguments. This identity uses the full tensor basis including
the identity and the standard (unnormalized) Pauli matrices.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem local_sum (x y z t : Bool) :
    (∑ a, pauli a x y * pauli a z t) = 2 * eye x t * eye z y := by
  rw [letter_sum]
  cases x <;> cases y <;> cases z <;> cases t <;>
    simp [pauli,entry,sign,eye,Complex.I_mul_I] <;> ring

theorem matrix_sum (x y z t : Spin J) :
    (∑ w, matrix w x y * matrix w z t) = (2:ℂ)^Fintype.card J * eye x t * eye z y := by
  simp only [matrix,tens,Function.comp_apply,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => pauli a (x i) (y i) * pauli a (z i) (t i))]
  simp only [local_sum,prod_mul_distrib,prod_const,card_univ]
  have k (a b : Spin J) : (∏ i, eye (a i) (b i)) = eye a b :=
    congrFun (congrFun (tens_eye (J := J)) a) b
  rw [k,k]

theorem parseval (A B C D : Spin J → ℂ) :
    (∑ w, form A B (matrix w) * form C D (matrix w)) =
      (2:ℂ)^Fintype.card J * form A D eye * form C B eye := by
  let c := (2:ℂ)^Fintype.card J
  have step (x y z t : Spin J) :
      (∑ w, conj (A x) * B y * matrix w x y * (conj (C z) * D t * matrix w z t)) =
        conj (A x) * B y * (conj (C z) * D t) * (c * eye x t * eye z y) := by
    unfold c
    rw [← matrix_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have reorder (f : Word J → Spin J → Spin J → Spin J → Spin J → ℂ) :
      (∑ w, ∑ x, ∑ y, ∑ z, ∑ t, f w x y z t) = ∑ x, ∑ y, ∑ z, ∑ t, ∑ w, f w x y z t := by
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [form_eye,form_eye]
  simp only [form,sum_mul,mul_sum]
  rw [reorder (fun w z t x y => conj (A x) * B y * matrix w x y * (conj (C z) * D t * matrix w z t))]
  simp only [step]
  simp [eye,c]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

assert_kernel_only matrix_sum
assert_kernel_only parseval
end
end TetraStereo.Clar.Quantum
