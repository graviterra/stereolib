import TetraStereo.Engine.RingRotorSplitMatrixAnchorSeparation

/-! # Shared labels within a limiting interval and independent labels across intervals -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal NNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor

open Launch (normal)
open Launch.FiniteShift (standard)
variable {ι : Type} [Fintype ι]

open Spectral
open Launch (stream bath Bath)
open Inverse (Pair infoAt record info_pos record_pos)
open TetraStereo.Engine.RingSaddle.Profile (energy)

variable {κ : Type} [Fintype κ]
variable (H : ℕ → Horizon) (s : ℕ → ι → ℝ)

theorem separated (hs : ∀ i j, i ≠ j →
    Across H (fun n => s n i) (fun n => s n j) ∨ Across H (fun n => s n j) (fun n => s n i)) :
    Tendsto (fun n => (H n).panel (s n)) atTop
      (𝓝 (⟨standard ι, inferInstance⟩ : ProbabilityMeasure (ι → ℝ))) := by
  refine independent (fun n => (H n).gaussian (s n)) (fun n i => (H n).corr_self _) ?_
  intro i j hij
  rcases hs i j hij with h|h
  · exact h.limit
  exact h.limit.congr fun n => (H n).corr_symm _ _

theorem joint (l : ι → κ)
    (hs : ∀ i j, l i = l j → Same H (fun n => s n i) (fun n => s n j))
    (hd : ∀ i j, l i ≠ l j →
      Across H (fun n => s n i) (fun n => s n j) ∨ Across H (fun n => s n j) (fun n => s n i)) :
    Tendsto (fun n => (H n).panel (s n)) atTop (𝓝 (labels l)) := by
  classical
  refine convergence (fun n => (H n).gaussian (s n)) (labels_gaussian l)
    (fun n i => (H n).corr_self _) ?_
  intro i j
  by_cases h : l i = l j
  · rw [delta,if_pos h]
    exact (hs i j h).limit
  rw [delta,if_neg h]
  rcases hd i j h with h'|h'
  · exact h'.limit
  exact h'.limit.congr fun n => (H n).corr_symm _ _

assert_kernel_only separated
assert_kernel_only joint
end TetraStereo.Engine.RingSaddle.Vary.Anchor
