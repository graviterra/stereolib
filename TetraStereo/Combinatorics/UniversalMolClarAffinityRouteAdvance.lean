import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteBudget

/-! # A nonnegative local supermartingale for every remaining adaptive choice -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F G : Site → Z → Bra} {h : List Mask} {A B T : Mask}

theorem step_score (pad : Z) (y : Site → Z)
    (f : ∀ i, Frame (F i)) (g : ∀ i, Frame (G i))
    (a : Nested h) (b : curr h ⊆ B) (d : ∀ i ∈ curr h, G i = F i) :
    (∑ w ∈ Batch.segment pad (labels (curr h)) y, score pad (B::h) G w) ≤
      score pad h F y := by
  have t : Extends (labels (curr h)) (labels (curr (B::h))) :=
    fun i p => (labels_mem _ _).mpr (b ((labels_mem _ _).mp p))
  unfold score
  rw [←segment_refine t]
  exact (advance_fixed g pad y b).trans_eq (score_change a pad y f g d)

theorem score_nonnegative (pad : Z) (y : Site → Z)
    (f : ∀ i, Frame (F i)) (n : Good F)
    (a : Nested h) (k : ℕ) (e : h.length + k = 3)
    (w : k = 0 → curr h = univ) :
    0 ≤ score pad h F y := by
  induction k generalizing h y with
  | zero =>
    have u := score_end a (by omega) (w rfl) n pad y
    exact (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans u
  | succ k ih =>
    apply le_trans _ (step_score pad y f f a (subset_univ _) (by simp))
    refine sum_nonneg fun z _ => ih z ?_ ?_ ?_
    · exact ⟨a,subset_univ _⟩
    · simp only [List.length_cons]; omega
    exact fun _ => rfl

assert_kernel_only step_score
assert_kernel_only score_nonnegative

end
end TetraStereo.Clar.Affinity.Route
