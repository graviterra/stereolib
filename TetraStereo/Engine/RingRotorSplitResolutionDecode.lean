import TetraStereo.Engine.RingRotorSplitResolutionClock
import TetraStereo.Engine.RingRotorSplitResolutionGeneric

/-! # Reading the drift from an identified clock -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Resolution

variable {n : ℕ} {L : ℝ}

theorem decode (ν : ℝ → Measure (Word n)) [∀ δ, IsProbabilityMeasure (ν δ)]
    (read : Word n → ℝ) (hinj : Function.Injective read)
    (hν : ∀ δ ∈ Icc (1:ℝ) 2, ClockLaw (ν δ) L δ)
    (hL : 0 < L) (hn : 0 < n) :
    ∃ f, Accurate (fun δ => (ν δ).map read) f (L^2/n) := by
  classical
  let g (u : ℝ) := if u ∈ Set.range read then estimate L (Function.invFun read u) else 1
  have hg : Measurable g := by
    apply (measurable_const (a := (1:ℝ))).measurable_of_countable_ne
    exact (Set.countable_range read).mono fun u h => by
      by_contra hu
      exact h (by simp only [g,if_neg hu])
  have hr (w : Word n) : g (read w) = estimate L w := by
    simp [g,Function.leftInverse_invFun hinj w]
  let f := fun u => max 1 (g u)
  have hf : Measurable f := measurable_const.max hg
  refine ⟨f,hf,fun _ => le_max_left _ _,?_⟩
  intro δ hδ
  have hi : Measurable (fun u => (f u - δ)^2) := by fun_prop
  constructor
  · exact (integrable_map_measure hi.aestronglyMeasurable
      (measurable_of_countable read).aemeasurable).mpr Integrable.of_finite
  rw [integral_map (measurable_of_countable read).aemeasurable hi.aestronglyMeasurable]
  apply le_trans _ ((hν δ hδ).error hL hn)
  refine integral_mono Integrable.of_finite Integrable.of_finite ?_
  intro w
  change (max 1 (g (read w)) - δ)^2 ≤ (estimate L w - δ)^2
  rw [hr]
  rcases le_total (estimate L w) 1 with h|h
  · rw [max_eq_left h]
    nlinarith [hδ.1]
  · rw [max_eq_right h]

assert_kernel_only decode
end TetraStereo.Engine.RingSaddle.Resolution
