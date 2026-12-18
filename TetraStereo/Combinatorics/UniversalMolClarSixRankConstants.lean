import TetraStereo.Combinatorics.UniversalMolClarSixRankSparse

/-! # The field of definition of a finite linear code
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Frame
variable {I J : Type*} [Fintype I] [Fintype J] {S : Finset ℂ}
  {F : (I → ℂ) →ₗ[ℂ] (J → ℂ)}

def constants (F : (I → ℂ) →ₗ[ℂ] (J → ℂ)) :=
  entries (fun p : I × J => F (Pi.single p.1 1) p.2)

omit [Fintype J] in
theorem sum_eq (F : (I → ℂ) →ₗ[ℂ] (J → ℂ)) (x : I → ℂ) (j : J) :
    F x j = ∑ i : I, x i * F (Pi.single i 1) j := by
  have t : x = ∑ i : I, x i • (Pi.single i 1 : I → ℂ) := by
    funext i
    rw [Finset.sum_apply,sum_eq_single i]
    · simp
    · intro k _ n
      simp [Pi.single_eq_of_ne n.symm]
    simp
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
    congrArg (fun v => F v j) t

theorem coefficient_mem (c : constants F ⊆ S) (i : I) (j : J) :
    F (Pi.single i 1) j ∈ S := c (entry _ (i,j))

theorem constant_matrix (c : constants F ⊆ S) (D : Differential ℂ)
    (a : ∀ z ∈ S, D.deriv z = 0) (x : I → ℂ) (j : J) :
    D.deriv (F x j) = F (D.deriv ∘ x) j := by
  rw [sum_eq F,sum_eq F (D.deriv ∘ x),map_sum]
  apply sum_congr rfl
  intro i _
  rw [Derivation.leibniz,a _ (coefficient_mem c i j)]
  simp [mul_comm]

theorem code_algebra (c : constants F ⊆ S) {x : I → ℂ}
    (a : ∀ i, x i ∈ S) (j : J) :
    F x j ∈ rational S := by
  rw [sum_eq F]
  exact (rational S).sum_mem fun i _ =>
    (rational S).mul_mem (algebra_gen (a i)) (algebra_gen (coefficient_mem c i j))

variable {H : Type*} [Fintype H] {G : (I → ℂ) →ₗ[ℂ] Curve.Vector H}

theorem stable_rep (c : constants G ⊆ S) : Stable (rep G) S := by
  intro D a x
  change @Differential.mapCoeffs ℂ _ D (tensor H (G x)) = tensor H (G _)
  simp only [tensor_eq,map_sum,Differential.mapCoeffs_monomial,constant_matrix c D a]

assert_kernel_only stable_rep
assert_kernel_only code_algebra
end
end TetraStereo.Clar.Six.Rank
