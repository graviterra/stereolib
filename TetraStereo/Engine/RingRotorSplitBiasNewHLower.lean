import TetraStereo.Engine.RingRotorSplitBiasNewHBlock
import TetraStereo.Engine.RingRotorSplitMatrixDistribution

/-! # The uniform lower Hellinger inequality from robust recovery -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

open Power Affinity


namespace Cusp
variable (P : Cusp) [IsProbabilityMeasure P.law]

theorem overlap_nonneg_cost (s t : ℝ) :
    0 ≤ 1 - overlap volume (P.pdf s) (fun x => P.pdf s (x-t)) := by
  haveI : IsProbabilityMeasure (P.noise s) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  haveI : IsProbabilityMeasure ((P.noise s).map (fun x => t+x)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  rw [← (P.noise_density s).affinity (P.density s t)]
  exact sub_nonneg.mpr (((P.noise_density s).tilt (P.density s t)).bounds.2)

omit [IsProbabilityMeasure P.law] in
theorem bounded_cost {s t L : ℝ} (hs : 0 ≤ s) (ht : |t| ≤ L) :
    cost P.κ s t ≤ cost P.κ 0 (max 1 L) := by
  let A := max 1 L
  have ha : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have he : |t| ≤ |A| := (ht.trans (le_max_right _ _)).trans (le_abs_self A)
  refine (cost_mono P.small.le P.large.le hs he).trans ?_
  change cost P.κ s A ≤ cost P.κ 0 A
  rw [cost,cost,zero_add,abs_of_pos ha]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (rpow_le_rpow ha.le (le_add_of_nonneg_left hs) (sub_nonneg.mpr P.large.le))

/-- A uniform positive comparison constant on each bounded shift interval.
The proof uses only product absolute continuity and the actual cusp decoder. -/
theorem overlap_lower (hj : P.κ = 1 → P.left ≠ P.right) (L : ℝ) :
    ∃ c > 0, ∀ s ∈ Icc (0:ℝ) 1, ∀ t : ℝ, |t| ≤ L →
      c * cost P.κ s t ≤ 1 - overlap volume (P.pdf s) (fun x => P.pdf s (x-t)) := by
  let X := {p : ℝ × ℝ // p.1 ∈ Icc (0:ℝ) 1 ∧ |p.2| ≤ L}
  let e : X → ℝ := fun i => cost P.κ i.val.1 i.val.2
  let h : X → ℝ := fun i => 1 - overlap volume (P.pdf i.val.1)
    (fun x => P.pdf i.val.1 (x-i.val.2))
  have hs (f : ℕ → X) (hf : Summable (h ∘ f)) : Summable (e ∘ f) :=
    P.scalar_summable hj (s := fun n => (f n).val.1) (t := fun n => (f n).val.2)
      (fun n => (f n).property.1) (fun _ => P.noise_density _) (fun _ => P.density _ _) hf
  obtain ⟨c,hc,hu⟩ := Amplify.bound
    (fun i : X => cost_nonneg i.property.1.1 P.κ i.val.2)
    (fun i => P.bounded_cost i.property.1.1 i.property.2)
    (fun i : X => P.overlap_nonneg_cost i.val.1 i.val.2) hs
  exact ⟨c,hc,fun s hs t ht => hu ⟨(s,t),hs,ht⟩⟩

assert_kernel_only overlap_lower
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
