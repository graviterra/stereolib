import TetraStereo.Combinatorics.UniversalMolClarSixRankLeaders

/-! # Nontrivial factor ambiguities contain a multiplicative rectangle
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Frame

variable {P Q R S : ℂ[X]}

theorem rectangle (f : Free P Q) (g : Free P R) (e : P*S = Q*R) :
    ∃ A B U V : ℂ[X], Free A B ∧ Free U V ∧ P = A*U ∧ Q = A*V ∧ R = B*U ∧ S = B*V := by
  obtain ⟨A,U,V,rfl,rfl,c,_⟩ := f.factor
  have a := left_ne_zero_of_mul f.nonzero.1
  have u := right_ne_zero_of_mul f.nonzero.1
  rw [mul_assoc,mul_assoc A V] at e
  have z := mul_left_cancel₀ a e
  have d : U ∣ R := c.dvd_of_dvd_mul_left (by rw [← z];exact dvd_mul_right _ _)
  obtain ⟨B,rfl⟩ := d
  rw [mul_comm U B] at g z ⊢
  refine ⟨A,B,U,V,?_,f.cancel,rfl,rfl,rfl,mul_left_cancel₀ u ?_⟩
  · rw [mul_comm A U,mul_comm B U] at g
    exact g.cancel
  rw [z]
  ring

theorem triangular (f : Free P Q) :
    ∃ X : Bool → ℂ[X], (∀ i, X i ≠ 0) ∧
      (X false).natDegree ≠ (X true).natDegree ∧
      ∀ A : Submodule ℂ ℂ[X], P ∈ A → Q ∈ A → ∀ i, X i ∈ A := by
  obtain ⟨p,q⟩ := f.nonzero
  have l : ∃ R : ℂ[X], R ≠ 0 ∧ R.natDegree ≠ Q.natDegree ∧
      ∀ A : Submodule ℂ ℂ[X], P ∈ A → Q ∈ A → R ∈ A := by
    by_cases h : P.natDegree = Q.natDegree
    swap
    · exact ⟨P,p,h,fun _ a _ => a⟩
    let c := P.leadingCoeff / Q.leadingCoeff
    have b := leadingCoeff_ne_zero.mpr q
    have v : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr p) b
    have m : P - C c * Q ≠ 0 := by
      intro t
      exact one_ne_zero (f.relation (a := 1) (b := c) (by simpa using sub_eq_zero.mp t)).1
    have r : P.degree = (C c * Q).degree := by
      rw [degree_C_mul v,degree_eq_natDegree p,degree_eq_natDegree q,h]
    have g : P.leadingCoeff = (C c * Q).leadingCoeff := by
      rw [leadingCoeff_mul,leadingCoeff_C,div_mul_cancel₀ _ b]
    have d := degree_sub_lt r p g
    rw [degree_eq_natDegree m,degree_eq_natDegree p,h] at d
    refine ⟨_,m,fun y => d.ne (congrArg _ y),?_⟩
    intro A a j
    rw [C_mul']
    exact A.sub_mem a (A.smul_mem _ j)
  obtain ⟨R,r,t,y⟩ := l
  refine ⟨fun i => if i then Q else R,?_,t,?_⟩
  · rintro (_|_) <;> assumption
  rintro A a j (_|_)
  · exact y A a j
  exact j

assert_kernel_only rectangle
assert_kernel_only triangular
end
end TetraStereo.Clar.Six.Rank
