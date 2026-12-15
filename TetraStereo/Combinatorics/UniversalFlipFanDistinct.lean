import TetraStereo.Combinatorics.UniversalFlipFanMotion

/-!
# Distinct vertices in a tetrahedral fan

Positive cell distances separate every pair sharing a cell. Two tips
can coincide only if their squared distances to the shared site C agree.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip
variable {J : Type} [Nonempty J] {l L : ℝ} {k : J → ℝ} {p : (Fin 3 ⊕ J) → V}

theorem Model.injective_iff (h : Model l L k p) (hl : 0 < l) (hk : ∀ j, 0 < k j) :
    Function.Injective p ↔ ∀ i j, i ≠ j → k i = k j → p (.inr i) ≠ p (.inr j) := by
  constructor
  · exact fun inj _ _ ne _ eq => ne (Sum.inr.inj (inj eq))
  intro tips
  obtain ⟨s,hs,hf⟩ := h
  have distinct {a b : V} {r : ℝ} (hr : 0 < r) (eq : ‖a-b‖^2 = r) : a ≠ b := by
    rintro rfl
    simp at eq
    exact hr.ne eq
  have cross (i : Fin 3) (j : J) : p (.inl i) ≠ p (.inr j) := by
    obtain ⟨_,_,_,ax,bx,cx⟩ := hf j
    fin_cases i
    · exact distinct one_pos ax
    · exact distinct one_pos bx
    exact distinct (hk j) cx
  have face (i j : Fin 3) (eq : p (.inl i) = p (.inl j)) : i = j := by
    obtain ⟨a⟩ := ‹Nonempty J›
    obtain ⟨ab,ac,bc,_⟩ := hf a
    have x : p (.inl 0) ≠ p (.inl 1) := distinct (hl.trans_le hs.1) ab
    have y : p (.inl 0) ≠ p (.inl 2) := distinct one_pos ac
    have z : p (.inl 1) ≠ p (.inl 2) := distinct one_pos bc
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (x eq).elim | exact (y eq).elim | exact (z eq).elim |
        exact (x eq.symm).elim | exact (y eq.symm).elim | exact (z eq.symm).elim
  have rad (j : J) : ‖p (.inl 2)-p (.inr j)‖^2 = k j := (hf j).2.2.2.2.2
  rintro (i|i) (j|j) eq
  · exact congrArg Sum.inl (face i j eq)
  · exact (cross i j eq).elim
  · exact (cross j i eq.symm).elim
  by_cases e : i = j
  · exact congrArg Sum.inr e
  exact (tips i j e (by rw [← rad i,← rad j,eq]) eq).elim

assert_kernel_only Model.injective_iff

end TetraStereo.Combinatorics.Universal.Flip.Fan
