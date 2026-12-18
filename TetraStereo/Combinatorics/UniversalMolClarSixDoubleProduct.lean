import TetraStereo.Combinatorics.UniversalMolClarSixDoubleSupplement

/-! # 4d−7 normalized product probabilities for d = 4r+4 and binary weight of r at least two
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {r : ℕ} {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : V →ₗ[ℂ] Vector J}

theorem menu (p : 2 ≤ alpha r) :
    ∃ S : Finset ℂ, S.card = 2*(4*r+4)-6 ∧ FlexibleMenu (4*r+3) S := by
  obtain ⟨S,w,h,f⟩ := family p
  exact ⟨S,by omega,h,f⟩

theorem local_product (p : 2 ≤ alpha r) (i : Function.Injective F)
    (q : Module.finrank ℂ V = 4*r+4) :
    ∃ W : Fin (4*(4*r+4)-7) → Rows J,
      (∀ t j, ∑ b, conj (W t j b) * W t j b = 1) ∧
      ∀ x y, (∀ t, Complex.normSq (response J (F x) (W t)) =
          Complex.normSq (response J (F y) (W t))) →
        ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y := by
  obtain ⟨S,e,h⟩ := menu p
  have a := h.local i q
  rwa [show 2*(4*r+3)+1+S.card = 4*(4*r+4)-7 by omega] at a

theorem subspace (p : 2 ≤ alpha r) (U : Submodule ℂ (Vector J))
    (q : Module.finrank ℂ U = 4*r+4) :
    ∃ R : J → Dial, ∃ S : Finset ℂ, cost univ.toList R = 4*r+3 ∧
      S.card = 2*(4*r+4)-6 ∧ Above S ∧ Identifies R U.subtype (4*r+3) S := by
  obtain ⟨S,e,h⟩ := menu p
  obtain ⟨R,l,t⟩ := h.product U.subtype_injective q
  exact ⟨R,S,l,e,h.above,t⟩

open Menu
variable {I : Type*} [Fintype I] {A : (I → ℂ) →ₗ[ℂ] Vector J}

theorem supplement (p : 2 ≤ alpha r) (i : Function.Injective A)
    (q : Fintype.card I = 4*r+4) : LocalSupplement A (2*(4*r+4)-6) := by
  obtain ⟨S,e,h⟩ := menu p
  exact e ▸ h.supplement i q

open Quantum Inertia Matching Support
variable [DecidableEq I] {E : I → I → Prop}

theorem matching (p : 2 ≤ alpha r) (c : Chart E)
    (q : Fintype.card (Drawing E) = 4*r+4) : Adequate E (2*(4*r+4)-6) := by
  obtain ⟨S,e,h⟩ := menu p
  exact e ▸ h.matching c q

assert_kernel_only local_product
assert_kernel_only subspace
assert_kernel_only supplement
assert_kernel_only matching
end
end TetraStereo.Clar.Six.Double
