import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuOdd

/-! # A joint Hopf–Stiefel and rank-one obstruction
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {J H S T : Type*} [Fintype J] [Fintype H] [Fintype S] [Fintype T]
  {p q : ℕ}

theorem stiefel {V : RVec J →ₗ[ℝ] RVec H} (i : Function.Injective V)
    (A : S → H → ℂ) (L : T → Reading H)
    (a : p+1 + Fintype.card S * 2 ≤ Fintype.card J) (b : q+1 ≤ Fintype.card J)
    (r : (((p+q).choose p : ℕ) : ZMod 2) ≠ 0) (d : Fintype.card T < p+q) :
    ∃ x y : RVec J,
      Rivals (wave (V x) (V y)) (wave (V x) (-(V y))) ∧
      (∀ j, score (A j) (wave (V x) (V y)) = score (A j) (wave (V x) (-(V y)))) ∧
      (∀ j, L j (gram (vector (wave (V x) (V y)))) =
        L j (gram (vector (wave (V x) (-(V y)))))) := by
  obtain ⟨U,u,e⟩ := kernel_space (p := p+1) V (fun j : S × Bool => component (A j.1) j.2)
    (by simpa using a)
  obtain ⟨W,w,_⟩ := subspace (J := J) ⊤ (p := q+1) (by simpa using b)
  obtain ⟨x,y,c,z⟩ := odd_normal (U := V.comp U) (V := V.comp W)
    (i.comp u) (i.comp w) L (Fintype.card_fin _) (Fintype.card_fin _) r d
  exact ⟨U x,W y,c,fun j => invisible (fun t => e x (j,t)),z⟩

def toll (n p r : ℕ) := min r ((n-(p+1))/2)

theorem combined {V : RVec J →ₗ[ℝ] RVec H} (i : Function.Injective V)
    (A : S → H → ℂ) (L : T → Reading H)
    (a : p+1 ≤ Fintype.card J) (b : q+1 ≤ Fintype.card J)
    (r : (((p+q).choose p : ℕ) : ZMod 2) ≠ 0)
    (h : Fintype.card S + Fintype.card T <
      p + q + toll (Fintype.card J) p (Fintype.card S)) :
    ∃ x y : RVec J,
      Rivals (wave (V x) (V y)) (wave (V x) (-(V y))) ∧
      (∀ j, score (A j) (wave (V x) (V y)) = score (A j) (wave (V x) (-(V y)))) ∧
      (∀ j, L j (gram (vector (wave (V x) (V y)))) =
        L j (gram (vector (wave (V x) (-(V y)))))) := by
  obtain ⟨R,_,m⟩ := exists_subset_card_eq (s := (univ : Finset S))
    (n := toll (Fintype.card J) p (Fintype.card S)) (by rw [card_univ]; exact min_le_left _ _)
  let keep (j : R) := A j.val
  let rest : (↥(Rᶜ) ⊕ T) → Reading H := Sum.elim (fun j => readout (A j.val)) L
  have k : p+1 + Fintype.card R * 2 ≤ Fintype.card J := by
    rw [Fintype.card_coe,m]
    unfold toll
    omega
  have d : Fintype.card (↥(Rᶜ) ⊕ T) < p+q := by
    rw [Fintype.card_sum,Fintype.card_coe,card_compl,m]
    unfold toll at h ⊢
    omega
  obtain ⟨x,y,hv,g,z⟩ := stiefel i keep rest k b r d
  refine ⟨x,y,hv,?_,fun j => z (.inr j)⟩
  intro j
  by_cases t : j ∈ R
  · exact g ⟨j,t⟩
  simpa only [rest,Sum.elim_inl,readout_score] using z (.inl ⟨j,mem_compl.mpr t⟩)

assert_kernel_only stiefel
assert_kernel_only combined
end
end TetraStereo.Clar.Six.Menu
