import TetraStereo.Combinatorics.UniversalMolClarSixEightProduct

/-! # Three qubits and fixed supplements in the doubling family
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


theorem three_qubits :
    ∃ W : Fin 26 → Fin 3 → Bool → ℂ,
      (∀ t j, ∑ b, conj (W t j b) * W t j b = 1) ∧
      ∀ x y : (Fin 3 → Bool) → ℂ,
      (∀ t, Complex.normSq (∑ v, (∏ j, W t j (v j)) * x v) =
            Complex.normSq (∑ v, (∏ j, W t j (v j)) * y v)) →
        ∃ c : ℂ, Complex.normSq c = 1 ∧ x = c • y := by
  have n : Module.finrank ℂ (Vector (Fin 3)) = 7+1 := by
    change Module.finrank ℂ ((Fin 3 → Bool) → ℂ) = _
    rw [Module.finrank_pi]
    simp
  have e (x : Vector (Fin 3)) (p : Rows (Fin 3)) :
      response (Fin 3) x p = ∑ v, (∏ j, p j (v j)) * x v := by
    rw [response_at]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext v
    simp
  obtain ⟨S,w⟩ := seven
  obtain ⟨W,h,t⟩ := w.local (F := LinearMap.id (M := Vector (Fin 3))) (J := Fin 3)
    (by decide) Function.injective_id n
  refine ⟨W,h,fun x y a => t x y (fun i => ?_)⟩
  rw [e,e]
  exact a i

open Menu Quantum Inertia
variable {J H : Type*} [Fintype J] [Fintype H] {m : ℕ} {S : Finset ℂ}
  {F : (J → ℂ) →ₗ[ℂ] Vector H}

theorem Robust.supplement (w : Robust m S)
    (i : Function.Injective F) (q : Fintype.card J = m+1) : LocalSupplement F (2*m-3) := by
  obtain ⟨R,_,r⟩ := w.product i ((Module.finrank_pi ℂ).trans q)
  let e := equivFinOfCardEq w.size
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

theorem Robust.matching (w : Robust m S) (c : Chart E)
    (q : Fintype.card (Drawing E) = m+1) : Adequate E (2*m-3) := by
  obtain ⟨R,_,r⟩ := w.product (F := spanMap E) (synthesize_inj c) ((Module.finrank_pi ℂ).trans q)
  let e := equivFinOfCardEq w.size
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

theorem matching_tower (l : ℕ) (c : Chart E)
    (q : Fintype.card (Drawing E) = 7*2^l+1) : Adequate E (2*(7*2^l)-3) := by
  obtain ⟨S,h⟩ := tower l
  exact h.matching c q

assert_kernel_only three_qubits
assert_kernel_only Robust.supplement
assert_kernel_only matching_tower
end
end TetraStereo.Clar.Six.Eight
