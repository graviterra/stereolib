import TetraStereo.Combinatorics.UniversalMolClarSixDoubleLocal

/-! # Matching targets and fixed panels from arbitrary flexible lists
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Menu Quantum Inertia
variable {J H : Type*} [Fintype J] [Fintype H] {m : ℕ} {S : Finset ℂ}
  {F : (J → ℂ) →ₗ[ℂ] Vector H}

theorem FlexibleMenu.supplement (w : FlexibleMenu m S)
    (i : Function.Injective F) (q : Fintype.card J = m+1) : LocalSupplement F S.card := by
  obtain ⟨R,_,r⟩ := w.product i ((Module.finrank_pi ℂ).trans q)
  let e := equivFinOfCardEq (show S.card = S.card from rfl)
  refine ⟨fun j => basis R (e.symm j),fun _ => basis_local _ _,fun _ => basis_orthogonal _ _,?_⟩
  intro x y _ _ a b
  have u (j : Fin (2*m+1)) :
      probability R (base j) (F x) = probability R (base j) (F y) :=
    a _ (basis_real R (point j) (fun _ => false))
  have k (z : ℂ) (h : z ∈ S) : probability R z (F x) = probability R z (F y) := by
    have l := b (e ⟨z,h⟩)
    simp only [e.symm_apply_apply,product_score] at l
    exact l
  obtain ⟨c,t,f⟩ := r x y u k
  rw [f,map_smul,Support.phase_gram _ t]

open Matching Support
variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}

theorem FlexibleMenu.matching (w : FlexibleMenu m S) (c : Chart E)
    (q : Fintype.card (Drawing E) = m+1) : Adequate E S.card := by
  obtain ⟨R,_,r⟩ := w.product (F := spanMap E) (synthesize_inj c) ((Module.finrank_pi ℂ).trans q)
  let e := equivFinOfCardEq (show S.card = S.card from rfl)
  refine ⟨fun j => basis R (e.symm j),fun _ => product_basis _ _,?_⟩
  intro f g d a b
  have h := d.confine_x c (have_z a) (have_x a)
  obtain ⟨x,rfl⟩ := drawn_vector.mp d
  obtain ⟨y,rfl⟩ := drawn_vector.mp h
  have k (z : ℂ) (u : z ∈ S) :
      probability R z (spanMap E x) = probability R z (spanMap E y) := by
    have l := b (e ⟨z,u⟩)
    simp only [e.symm_apply_apply] at l
    rw [←probe_product,←probe_product]
    exact l
  obtain ⟨s,t,j⟩ := r x y (fun z => have_base a z) k
  change gram (vector (spanMap E x)) = gram (vector (spanMap E y))
  rw [j,map_smul,phase_gram _ t]

assert_kernel_only FlexibleMenu.supplement
assert_kernel_only FlexibleMenu.matching
end
end TetraStereo.Clar.Six.Double
