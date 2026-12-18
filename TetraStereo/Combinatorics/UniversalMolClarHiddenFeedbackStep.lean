import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackProduct

/-! # One adaptive batch dominates the partial comparison at its parent -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch Feedback
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {r : Bool}
  {y : Sites I → Z} {L : (Sites I → Z) → Sites I → Z → Bra}

theorem Layout.experiment_step (r : Bool) (pad : Z) (y : Sites I → Z)
    (f : ∀ i, Frame (F i)) (g : ∀ i, Frame (G i))
    (u : Extends A B) (e : ∀ i, A i = true → G i = F i) :
    ∃ H : (Sites I → Z) → (Fin n → Bool) → (Fin n → Bool) → ℝ,
      (∀ z d, Distribution (H z d)) ∧
      ∀ b c, l.experiment r pad A F y b c =
        ∑ z ∈ Batch.segment pad A y, ∑ d, l.experiment r pad B G z b d * H z d c := by
  choose T h t using fun i => l.cut_step r pad y i f g u e
  refine ⟨fun z d c => ∏ i, T i ((l.groups z).1 i) (d i) (c i),
    fun z d => prod_dist (fun i => h i ((l.groups z).1 i) (d i)),fun b c => ?_⟩
  let U i z := partialCut r pad ((l.groups B).1 i) ((l.groups G).1 i) z b
  let R j := rear pad ((l.groups B).2 j) ((l.groups G).2 j)
  let S i z := ∑ d, U i z d * T i z d (c i)
  have eq (z : Sites I → Z) :
      (∑ d, l.experiment r pad B G z b d * ∏ i, T i ((l.groups z).1 i) (d i) (c i)) =
        (∏ i, S i ((l.groups z).1 i)) * ∏ j, R j ((l.groups z).2 j) :=
    prod_distribution (fun i => U i ((l.groups z).1 i))
      (fun i d => T i ((l.groups z).1 i) d (c i)) _
  dsimp only
  simp_rw [eq]
  rw [l.segment_total pad A y S R]
  unfold S U R experiment
  simp only [t,l.dimer_step pad y _ f g u e]

assert_kernel_only Layout.experiment_step

end
end TetraStereo.Clar.Hidden
