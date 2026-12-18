import TetraStereo.Combinatorics.UniversalMolClarSixMasterRankOne

/-! # Normalized product measurements and the fixed supplementary price
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {d : ℕ} {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : V →ₗ[ℂ] Vector J}

theorem local_product (h : 3 ≤ alpha (d-1)) (i : Function.Injective F)
    (q : Module.finrank ℂ V = d) :
    ∃ W : Fin (4*d-6) → Rows J,
      (∀ t j, ∑ b, conj (W t j b) * W t j b = 1) ∧
      ∀ x y, (∀ t, Complex.normSq (response J (F x) (W t)) =
          Complex.normSq (response J (F y) (W t))) →
        ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y := by
  have p := dimension h
  obtain ⟨S,w⟩ := robust h
  have a := w.local (by omega) i (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at a

theorem subspace (h : 3 ≤ alpha (d-1)) (U : Submodule ℂ (Vector J))
    (q : Module.finrank ℂ U = d) :
    ∃ R : J → Dial, ∃ S : Finset ℂ, cost univ.toList R = d-1 ∧
      S.card = 2*d-5 ∧ Above S ∧ Identifies R U.subtype (d-1) S := by
  have p := dimension h
  obtain ⟨S,w⟩ := robust h
  obtain ⟨R,e,r⟩ := w.product U.subtype_injective (by omega)
  exact ⟨R,S,e,by rw [w.size];omega,w.above,r⟩

open Menu
variable {I : Type*} [Fintype I] {A : (I → ℂ) →ₗ[ℂ] Vector J}

theorem supplement (h : 3 ≤ alpha (d-1)) (i : Function.Injective A)
    (q : Fintype.card I = d) : LocalSupplement A (2*d-5) := by
  have p := dimension h
  obtain ⟨S,w⟩ := robust h
  rw [show 2*d-5 = 2*(d-1)-3 by omega]
  exact w.supplement i (by omega)

open Quantum Inertia Matching Support
variable [DecidableEq I] {E : I → I → Prop}

theorem matching (h : 3 ≤ alpha (d-1)) (c : Chart E)
    (q : Fintype.card (Drawing E) = d) : Adequate E (2*d-5) := by
  have p := dimension h
  obtain ⟨S,w⟩ := robust h
  rw [show 2*d-5 = 2*(d-1)-3 by omega]
  exact w.matching c (by omega)

assert_kernel_only local_product
assert_kernel_only subspace
assert_kernel_only supplement
assert_kernel_only matching
end
end TetraStereo.Clar.Six.Master
