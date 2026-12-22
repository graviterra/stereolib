import TetraStereo.Engine.RingRotorSplitLaunchNewInfinite

/-!
# A record involution and the full minimax risk

Reconstruct the bath from the first launch, reflect it, and simulate from
the second. This swaps the two record laws even for singular alternatives.
Averaging a Bayes decision with its reflected reverse equalizes its two
conditional errors without changing their average.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Split
open MeasureTheory ProbabilityTheory GaussianBound Set SplitTime

namespace Decision

private theorem bounded_rule {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (p : X → ℝ) (hp : Measurable p)
    (hb : ∀ z, p z ∈ Icc (0 : ℝ) 1) : Integrable p μ :=
  Integrable.of_bound hp.aestronglyMeasurable 1 (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb z).1]
    exact (hb z).2)

/-- A measurable swap of the two laws turns any attained minimum average
error into an attained minimax error with the same value. -/
theorem balanced_of_swap {X : Type} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : X → X} (hF : Measurable F) (h₁ : P.map F = Q) (h₂ : Q.map F = P)
    {r : ℝ} (h : IsLeast (risks P Q) r) : Launch.OptimalError P Q r := by
  refine ⟨?_, fun p hp hb => h.2 ⟨p, hp, hb, rfl⟩⟩
  obtain ⟨p, hp, hb, hr⟩ := h.1
  let q := fun z => 1 - p z
  have hq : Measurable q := measurable_const.sub hp
  have hqb (z) : q z ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hb z).2, sub_le_self _ (hb z).1⟩
  refine ⟨fun z => (p z + q (F z)) / 2, by fun_prop, ?_, ?_, ?_⟩
  · intro z
    constructor <;> linarith only [(hb z).1, (hb z).2, (hqb (F z)).1, (hqb (F z)).2]
  · rw [integral_div, integral_add (bounded_rule P p hp hb)
        (bounded_rule P (fun z => q (F z)) (hq.comp hF) (fun z => hqb (F z))),
      ← integral_map hF.aemeasurable hq.aestronglyMeasurable, h₁, add_comm]
    exact hr
  · have he : (fun z => 1 - (p z + q (F z)) / 2) = fun z => (q z + p (F z)) / 2 := by
      funext z
      unfold q
      ring
    rw [he, integral_div, integral_add (bounded_rule Q q hq hqb)
        (bounded_rule Q (fun z => p (F z)) (hp.comp hF) (fun z => hb (F z))),
      ← integral_map hF.aemeasurable hp.aestronglyMeasurable, h₂]
    exact hr

assert_kernel_only balanced_of_swap
end Decision

namespace Schedule

variable {ι : Type} (S : Schedule ι) (x y : Phase ι)

/-- A deterministic transformation of the observed positions alone. -/
def swap (q : ℕ → ι → ℝ) := S.positions y (-S.read x q)

theorem measurable_swap (hm : S.Regular) : Measurable (S.swap x y) :=
  (S.measurable_positions y hm).comp (S.measurable_read x hm).neg

theorem swap_left (w : Kicks ι) :
    S.swap x y (S.positions x w) = S.positions y (-w) := by
  rw [swap, S.recover x w]

theorem swap_right (w : Kicks ι) :
    S.swap x y (S.positions y w) = S.positions x (-w) := by
  rw [S.replay y x, swap_left, S.replay y x]
  congr 1
  abel

theorem swap_involutive : Function.Involutive (S.swap x y) := by
  intro q
  rw [← S.positions_read x q]
  rw [swap_left, swap_right, neg_neg]

private theorem reflect (ι : Type) :
    (white ι).map (fun w => -w) = white ι := by
  change (white ι).map (fun w i => -(w i)) = _
  rw [white, Measure.infinitePi_map_pi _ (f := fun _ : ι => fun x : ℝ => -x)
    (fun _ => measurable_neg)]
  simp only [gaussianReal_map_neg, neg_zero]

/-- The same involution pushes each full law onto the other, even when
the records are mutually singular. -/
theorem swap_laws (hm : S.Regular) :
    (S.law x).map (S.swap x y) = S.law y ∧ (S.law y).map (S.swap x y) = S.law x := by
  constructor
  · have he : S.swap x y ∘ S.positions x = S.positions y ∘ (fun w => -w) :=
      funext (S.swap_left x y)
    rw [law, Measure.map_map (S.measurable_swap x y hm) (S.measurable_positions x hm), he,
      ← Measure.map_map (S.measurable_positions y hm) measurable_neg, reflect]
    rfl
  · have he : S.swap x y ∘ S.positions y = S.positions x ∘ (fun w => -w) :=
      funext (S.swap_right x y)
    rw [law, Measure.map_map (S.measurable_swap x y hm) (S.measurable_positions y hm), he,
      ← Measure.map_map (S.measurable_positions x hm) measurable_neg, reflect]
    rfl

/-- The limiting finite risk is simultaneously the exact equal-prior and
minimax value of the infinite record, attained by one randomized test. -/
theorem exact_record_minimax [Fintype ι] (hm : S.Regular) :
    Launch.OptimalError (S.law x) (S.law y) (⨅ n, S.prefixRisk x y n) := by
  haveI hx : IsProbabilityMeasure (S.law x) :=
    Measure.isProbabilityMeasure_map (S.measurable_positions x hm).aemeasurable
  haveI hy : IsProbabilityMeasure (S.law y) :=
    Measure.isProbabilityMeasure_map (S.measurable_positions y hm).aemeasurable
  obtain ⟨h₁,h₂⟩ := S.swap_laws x y hm
  exact Decision.balanced_of_swap (S.measurable_swap x y hm) h₁ h₂ (S.exact_record_limit x y hm).1

assert_kernel_only swap_left
assert_kernel_only swap_right
assert_kernel_only swap_involutive
assert_kernel_only swap_laws
assert_kernel_only exact_record_minimax
end Schedule
end TetraStereo.Engine.RingSaddle.Split
end
