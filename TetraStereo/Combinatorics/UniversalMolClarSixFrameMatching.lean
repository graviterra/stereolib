import TetraStereo.Combinatorics.UniversalMolClarSixFramePrice

/-! # Matching targets with all real readings and an arbitrary competing pure state
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Quantum Inertia Matching Support
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ} {E : I → I → Prop}

theorem matching_short (c : Chart E) (q : Fintype.card (Drawing E) = m+1)
    (p : 0 < m) (v : ∀ d : ℕ, m ≠ 2^d) : Adequate E (2*m-2) := by
  obtain ⟨R,S,_,w,r⟩ := product_retrieval (F := spanMap E) (synthesize_inj c)
    ((Module.finrank_pi ℂ).trans q) p v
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

theorem matching_price (c : Chart E) (q : Fintype.card (Drawing E) = m+1) (p : 0 < m) :
    Adequate E (2*m-2) ↔ ∀ d : ℕ, m ≠ 2^d := by
  refine ⟨?_,matching_short c q p⟩
  intro h d e
  have z := (Curve.sharp c (d := d) (by rw [q,e])).2 h
  rw [pow_succ,←e] at z
  omega

assert_kernel_only matching_short
assert_kernel_only matching_price
end
end TetraStereo.Clar.Six.Frame
