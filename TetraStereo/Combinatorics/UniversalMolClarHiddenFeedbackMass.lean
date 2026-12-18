import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackSplit
import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteAffinity

/-! # Conservation of partial branch probabilities under adaptive extension -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {A B : Site → Bool} {F G : Site → Z → Bra}
  {r : Bool} {pad : Z} {y : Site → Z}

namespace Feedback

def marginal (pad : Z) (A : Site → Bool) (F : Site → Z → Bra) (y : Site → Z) (b : Bool) :=
  ∑ z ∈ Batch.segment pad A y, law F b z

def partialCut (r : Bool) (pad : Z) (A : Site → Bool) (F : Site → Z → Bra) (y : Site → Z) :=
  cut r (marginal pad A F y false) (marginal pad A F y true)

theorem marginal_nonnegative (pad : Z) (A : Site → Bool) (F : Site → Z → Bra)
    (y : Site → Z) (b : Bool) : 0 ≤ marginal pad A F y b :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem marginal_step (pad : Z) (y : Site → Z) (b : Bool)
    (f : ∀ i, Frame (F i)) (g : ∀ i, Frame (G i))
    (u : Extends A B) (e : ∀ i, A i = true → G i = F i) :
    (∑ t ∈ Batch.segment pad A y, marginal pad B G t b) = marginal pad A F y b := by
  let a : Batch.Plan Site Z := ⟨pad,A,F,fun _ => G⟩
  have h : a.Valid := ⟨f,fun _ => g,fun _ => e⟩
  have k (H : Site → Z → Bra) (z) :
      law H b z = Complex.normSq (synthesis H selected (fun i => coefficient b i.1) z) := by
    rw [law,observed_sum]
    rfl
  unfold marginal
  rw [←segment_refine u]
  simp only [k]
  exact h.synthesis_mass y _ _

theorem partialCut_step (r : Bool) (pad : Z) (y : Site → Z)
    (f : ∀ i, Frame (F i)) (g : ∀ i, Frame (G i))
    (u : Extends A B) (e : ∀ i, A i = true → G i = F i) :
    ∃ T : (Site → Z) → Bool → Bool → ℝ, (∀ z d, Distribution (T z d)) ∧
      ∀ b c, partialCut r pad A F y b c =
        ∑ z ∈ Batch.segment pad A y, ∑ d, partialCut r pad B G z b d * T z d c :=
  splitting r _ _ _ (fun _ _ => marginal_nonnegative _ _ _ _ _)
    (fun _ _ => marginal_nonnegative _ _ _ _ _) (marginal_step pad y _ f g u e)
    (marginal_step pad y _ f g u e)

assert_kernel_only marginal_step
assert_kernel_only partialCut_step

end Feedback

end
end TetraStereo.Clar.Hidden
