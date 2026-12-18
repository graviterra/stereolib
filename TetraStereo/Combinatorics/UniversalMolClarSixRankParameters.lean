import TetraStereo.Combinatorics.UniversalMolClarSixRankJacobian

/-! # At most seven quarter-dimensions of independent signal coordinates
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Frame

variable {I H : Type*} {S B : Finset ℂ} {F : (I → ℂ) →ₗ[ℂ] ℂ[X]} {x : Panel I}

def Stable (F : (I → ℂ) →ₗ[ℂ] ℂ[X]) (S : Finset ℂ) :=
  ∀ D : Differential ℂ, (∀ a ∈ S, D.deriv a = 0) → ∀ y,
    @Differential.mapCoeffs ℂ _ D (F y) = F (D.deriv ∘ y)

theorem tangent (w : Stable F S)
    (e : row F 0 x * row F 3 x = row F 1 x * row F 2 x)
    (D : Differential ℂ) (a : ∀ z ∈ S, D.deriv z = 0) :
    (D.deriv ∘ x) ∈ LinearMap.ker (jac F x) := by
  have r (j : Fin 4) : @Differential.mapCoeffs ℂ _ D (row F j x) =
      row F j (D.deriv ∘ x) := w D a _
  have h := congrArg (@Differential.mapCoeffs ℂ _ D) e
  simp only [Derivation.leibniz,smul_eq_mul,r] at h
  rw [LinearMap.mem_ker]
  dsimp only [jac,LinearMap.coe_mk,AddHom.coe_mk]
  linear_combination h

theorem parameters [Fintype H] [Fintype I] (c : Covers B S) (b : Indep B)
    (i : Function.Injective F) (s : Sparse H (LinearMap.range F)) (w : Stable F S)
    (f : Free (row F 0 x) (row F 1 x)) (g : Free (row F 0 x) (row F 2 x))
    (e : row F 0 x * row F 3 x = row F 1 x * row F 2 x) :
    ∃ U, Covers U (S ∪ entries x) ∧ 4*U.card ≤ 4*B.card + 7*Fintype.card I := by
  obtain ⟨U,h,p⟩ := bound x _ b c (tangent w e)
  have r := jac_bound i s f g e
  refine ⟨U,h,(Nat.mul_le_mul_left 4 p).trans ?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add_left r _

assert_kernel_only parameters
end
end TetraStereo.Clar.Six.Rank
