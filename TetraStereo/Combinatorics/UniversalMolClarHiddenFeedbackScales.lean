import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackRays

/-! # Each tile outcome reduces to canonical Pauli rows with a common scalar -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Feedback

theorem representative {C : Site → Tri} (r : Bool) (e : r = true → ∀ i, C i ≠ 2) :
    ∃ G : Site → Bool → Bra, Palette G C ∧ Separated r (law G false) (law G true) := by
  cases r
  · exact ⟨_,palette_xyz C,separated_xyz (palette_xyz C) (fun i j => link_phase C i j)⟩
  let a (i) := decide (C i = 1)
  have t : (fun i => colorOf (a i)) = C := by
    funext i
    have h := e rfl i
    unfold a
    generalize C i = u at h ⊢
    fin_cases u <;> revert h <;> decide
  have p := palette_physical a
  rw [t] at p
  exact ⟨_,p,separated_xz p (e rfl) (physical_real a)⟩

private theorem formula {W : Type*} (H : Site → W → Bra) (b : Bool) (p : Site → W) :
    law H b p = ∑ s ∈ ({p} : Finset (Site → W)),
      Complex.normSq (synthesis H selected (fun i => coefficient b i.1) s) := by
  rw [sum_singleton,law,observed_sum]
  rfl

theorem law_scaled {Z : Type*} {F : Site → Z → Bra} {G : Site → Bool → Bra}
    {y : Site → Z} {z : Site → Bool} {t : Site → ℝ}
    (h : ∀ i, ket (F i (y i)) = t i • ket (G i (z i))) (b : Bool) :
    law F b y = (∏ i, t i) * law G b z := by
  have x (u v : Site → Bool) :
      conj (pulse F u y) * pulse F v y =
        (↑(∏ i, t i) : ℂ) * (conj (pulse G u z) * pulse G v z) := by
    simp only [pulse,map_prod,Complex.ofReal_prod,←prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [mul_comm,mul_comm (conj (G _ _ _))]
    have k := congrArg (fun m => m (v i) (u i)) (h i)
    simpa only [ket,rank,Matrix.of_apply,Matrix.smul_apply,Complex.real_smul] using k
  apply Complex.ofReal_injective
  rw [formula,formula,Complex.ofReal_mul,synthesis_square,synthesis_square]
  simp only [sum_singleton,x,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

assert_kernel_only representative
assert_kernel_only law_scaled

end Feedback

end
end TetraStereo.Clar.Hidden
