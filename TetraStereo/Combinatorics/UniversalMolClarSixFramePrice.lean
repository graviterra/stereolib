import TetraStereo.Combinatorics.UniversalMolClarSixFrameCode

/-! # Exactly when the fixed supplement can be reduced below 2n−3
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Menu Quantum Inertia
variable {J H : Type*} [Fintype J] [Fintype H]
  {F : (J → ℂ) →ₗ[ℂ] Vector H} {m : ℕ}

theorem short (i : Function.Injective F) (q : Fintype.card J = m+1)
    (p : 0 < m) (v : ∀ d : ℕ, m ≠ 2^d) : LocalSupplement F (2*m-2) := by
  obtain ⟨R,S,_,w,r⟩ := product_retrieval i ((Module.finrank_pi ℂ).trans q) p v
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

theorem price (b : RealBasis F) (i : Function.Injective F)
    (q : Fintype.card J = m+1) (p : 0 < m) :
    (LocalSupplement F (2*m-2) ↔ ∀ d : ℕ, m ≠ 2^d) ∧
    (Supplement F (2*m-2) ↔ ∀ d : ℕ, m ≠ 2^d) := by
  have a : Supplement F (2*m-2) → ∀ d : ℕ, m ≠ 2^d := by
    intro h d e
    have v := (exact_supplement b i (d := d) (by rw [q,e])).1.2 h
    omega
  exact ⟨⟨fun h => a h.scalar,short i q p⟩,⟨a,fun h => (short i q p h).scalar⟩⟩

theorem exact_iff (b : RealBasis F) (i : Function.Injective F)
    (q : Fintype.card J = m+1) (p : 0 < m) :
    IsLeast {k | LocalSupplement F k} (2*m-1) ↔ ∃ d : ℕ, m = 2^d := by
  constructor
  · intro h
    by_contra! v
    have t := h.2 (short i q p v)
    omega
  rintro ⟨d,v⟩
  rw [show 2*m-1 = 2*Fintype.card J-3 by omega]
  exact (exact_supplement b i (d := d) (by rw [q,v])).2

assert_kernel_only short
assert_kernel_only price
assert_kernel_only exact_iff
end
end TetraStereo.Clar.Six.Frame
