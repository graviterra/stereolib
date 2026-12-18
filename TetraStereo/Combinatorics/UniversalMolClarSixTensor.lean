import TetraStereo.Combinatorics.UniversalMolClarSixInlay

/-! # Factorization of Pauli readings on a disjoint extension -/
namespace TetraStereo.Clar.Six
open Finset Equiv Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

section
variable {H G W : Type*} [Fintype H] [Fintype G] [Fintype W]

theorem separated_sum (e : W ≃ H × G) (a : H → ℂ) (b : G → ℂ) :
    (∑ x, a (e x).1 * b (e x).2) = (∑ i, a i) * (∑ j, b j) := by
  rw [e.sum_comp (fun z => a z.1 * b z.2),Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]

theorem separated_pair (e : W ≃ H × G) (D M : Obs H) (E N : Obs G) :
    (∑ x, ∑ y, (D (e x).1 (e y).1 * E (e x).2 (e y).2) *
      (M (e x).1 (e y).1 * N (e x).2 (e y).2)) = Quantum.pair D M * Quantum.pair E N := by
  let a (i : H) := ∑ j, D i j * M i j
  let b (i : G) := ∑ j, E i j * N i j
  refine Eq.trans ?_ (separated_sum e a b)
  apply sum_congr rfl
  intro x _
  refine Eq.trans ?_ (separated_sum e (fun j => D (e x).1 j * M (e x).1 j)
    (fun j => E (e x).2 j * N (e x).2 j))
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

end

namespace Inlay
variable {I J K : Type*} (e : Inlay I J K) {r : ℕ}

theorem attach_gram [Fintype J] (A : Ens (Bits I) r) (v : Perm J) (x y : Bits K) :
    gram (e.attach A v) x y =
      gram A (e.parts x).1 (e.parts y).1 *
      gram (vector (Bonds.bond v)) (e.parts x).2 (e.parts y).2 := by
  simp only [gram,Fintype.sum_unique,vector,attach,map_mul,sum_mul]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

variable [Fintype I] [Fintype J] [Fintype K]

theorem word_weight (w : Quantum.Word (Sites K)) :
    weight w = weight (e.parts w).1 + weight (e.parts w).2 := by
  simp only [weight,card_filter]
  rw [←Equiv.sum_comp e.sites,Fintype.sum_sum_type]
  rfl

theorem word_matrix (w : Quantum.Word (Sites K)) (x y : Bits K) :
    matrix w x y = matrix (e.parts w).1 (e.parts x).1 (e.parts y).1 *
      matrix (e.parts w).2 (e.parts x).2 (e.parts y).2 := by
  rw [matrix,tens,←Equiv.prod_comp e.sites,Fintype.prod_sum_type]
  rfl

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem attach_read (A : Ens (Bits I) r) (v : Perm J) (w : Quantum.Word (Sites K)) :
    read (e.attach A v) (matrix w) = read A (matrix (e.parts w).1) *
      read (vector (Bonds.bond v)) (matrix (e.parts w).2) := by
  unfold Quantum.read
  conv_lhs =>
    rw [Quantum.pair]
    simp only [attach_gram,e.word_matrix w]
  exact separated_pair e.parts _ _ _ _

assert_kernel_only word_weight
assert_kernel_only attach_read
end Inlay
end
end TetraStereo.Clar.Six
