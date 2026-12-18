import TetraStereo.Combinatorics.UniversalMolClarHiddenFeedbackEnds

/-! # Composing a history-dependent stochastic map on each refined segment -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section

namespace Feedback

/-- Simulate the target from the source restricted to a finite segment.
No normalization is imposed across segments. -/
def Simulate {K U : Type*} [Fintype U] (E : Finset K)
    (P : Bool → K → ℝ) (Q : Bool → U → ℝ) :=
  ∃ H : K → U → ℝ, (∀ z ∈ E, Distribution (H z)) ∧
    ∀ b c, Q b c = ∑ z ∈ E, P b z * H z c

theorem simulation_refine {V Z U : Type*} [Fintype V] [DecidableEq V] [Fintype Z]
    [Fintype U] {pad : Z} {A B : V → Bool} {y : V → Z} (grow : Extends A B)
    {P : Bool → (V → Z) → ℝ} {Q : Bool → U → ℝ} {R : (V → Z) → Bool → U → ℝ}
    (step : ∃ H : (V → Z) → U → U → ℝ, (∀ z d, Distribution (H z d)) ∧
      ∀ b c, Q b c = ∑ z ∈ Batch.segment pad A y, ∑ d, R z b d * H z d c)
    (children : ∀ t, report pad A t = y → Simulate (Batch.segment pad B t) P (R t)) :
    Simulate (Batch.segment pad A y) P Q := by
  obtain ⟨H,h,w⟩ := step
  unfold Simulate at children
  choose! G g e using children
  let D (z) := report pad B z
  refine ⟨fun z c => ∑ d, G (D z) z d * H (D z) d c,?_,?_⟩
  · intro z hz
    have r : Distribution (G (D z) z) := g (D z)
      ((project grow pad z).trans (mem_filter.mp hz).2) z (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    refine ⟨fun c => sum_nonneg fun d _ => mul_nonneg (r.1 _) ((h _ _).1 _),?_⟩
    dsimp only
    rw [sum_comm]
    simpa only [←mul_sum,fun z d => (h z d).2,mul_one] using r.2
  intro b c
  rw [segment_refine grow,w]
  refine sum_congr rfl fun t ht => ?_
  simp_rw [e t (mem_filter.mp ht).2,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  have hz' : D z = t := (mem_filter.mp hz).2
  rw [hz',mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

assert_kernel_only simulation_refine

end Feedback

end
end TetraStereo.Clar.Hidden
