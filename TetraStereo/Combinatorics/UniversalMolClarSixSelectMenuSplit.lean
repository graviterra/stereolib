import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuRivals

/-! # Counting rank-one and unrestricted linear tests together
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {J H S T : Type*} [Fintype J] [Fintype H] [Fintype S] [Fintype T]

def charge (n r : ℕ) := n-1 + min r ((n-1)/2)

theorem mixed {V : RVec J →ₗ[ℝ] RVec H} (i : Function.Injective V)
    (A : S → H → ℂ) (L : T → Reading H)
    (h : Fintype.card S + Fintype.card T < charge (Fintype.card J) (Fintype.card S)) :
    ∃ x y : RVec J,
      Rivals (wave (V x) (V y)) (wave (V x) (-(V y))) ∧
      (∀ j, score (A j) (wave (V x) (V y)) = score (A j) (wave (V x) (-(V y)))) ∧
      (∀ j, L j (gram (vector (wave (V x) (V y)))) =
        L j (gram (vector (wave (V x) (-(V y)))))) := by
  let k := min (Fintype.card S) ((Fintype.card J-1)/2)
  obtain ⟨R,_,m⟩ := exists_subset_card_eq (s := (univ : Finset S)) (n := k)
    (by rw [card_univ]; exact min_le_left _ _)
  let keep (j : R) := A j.val
  let rest : (↥(Rᶜ) ⊕ T) → Reading H := Sum.elim (fun j => readout (A j.val)) L
  have a : Fintype.card R * 2 < Fintype.card J := by
    rw [Fintype.card_coe,m]
    unfold charge at h
    unfold k
    omega
  have b : Fintype.card (↥(Rᶜ) ⊕ T) + 1 < Fintype.card J := by
    rw [Fintype.card_sum,Fintype.card_coe,card_compl,m]
    unfold charge at h
    unfold k
    omega
  obtain ⟨x,y,hv,g,p⟩ := obstruction i keep rest a b
  refine ⟨x,y,hv,?_,fun j => p (.inr j)⟩
  intro j
  by_cases z : j ∈ R
  · exact g ⟨j,z⟩
  simpa only [rest,Sum.elim_inl,readout_score] using p (.inl ⟨j,mem_compl.mpr z⟩)

assert_kernel_only mixed
end
end TetraStereo.Clar.Six.Menu
