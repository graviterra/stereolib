import TetraStereo.Combinatorics.UniversalMolClarSixDoubleGeneral

/-! # Completing the lower degrees at a deficit of three
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {n : ℕ} {S : Finset ℂ}

theorem short_flexible (g : Generic S) (w : 2*n ≤ S.card+3) (p : RealSection n S)
    (q : ∀ T ⊆ S, S.card ≤ T.card+1 → RealSection (n-1) T) : Flexible n S := by
  intro k T u e
  by_cases b : S.card ≤ T.card
  · obtain rfl := eq_of_subset_of_card_le u b
    exact down p (by omega)
  by_cases t : S.card ≤ T.card+1
  · exact down (q T u t) (by omega)
  exact (g.restrict u).separate (by omega)

theorem Level.flex (h : Level n false S) (w : 2*n ≤ S.card+4) (g : Generic S) :
    Flexible n S := by
  intro k T u e
  by_cases b : S.card ≤ T.card
  · obtain rfl := eq_of_subset_of_card_le u b
    exact down h.top (by omega)
  by_cases t : S.card ≤ T.card+1
  · have y : RealSection (n-1) T := h.atList T u true false t
    exact down y (by omega)
  by_cases v : S.card ≤ T.card+2
  · have y : RealSection (n-1-1) T := h.atList T u true true v
    exact down y (by omega)
  exact (g.restrict u).separate (by omega)

theorem Level.finish (h : Level n false S) (w : S.card = 2*n-4) :
    ∃ T : Finset ℂ, T.card = 2*n-4 ∧ Above T ∧ Flexible n T := by
  obtain ⟨T,s,g,l⟩ := h.general
  exact ⟨T,s.trans w,l.above,l.flex (by omega) g⟩

assert_kernel_only short_flexible
assert_kernel_only Level.finish
end
end TetraStereo.Clar.Six.Double
