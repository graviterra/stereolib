import TetraStereo.Engine.RingRotorSplitBiasNewHLower

/-! # A single positive Hellinger constant for every smoothing and every translation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

open Power Affinity


namespace Cusp
variable (P : Cusp) [IsProbabilityMeasure P.law]

/-- The row size need not be bounded if the energy is truncated at one. -/
theorem overlap_global_lower (hj : P.κ = 1 → P.left ≠ P.right) :
    ∃ c > 0, ∀ s ∈ Icc (0:ℝ) 1, ∀ t : ℝ,
      c * min (cost P.κ s t) 1 ≤ 1 - overlap volume (P.pdf s) (fun x => P.pdf s (x-t)) := by
  let X := Icc (0:ℝ) 1 × ℝ
  let e : X → ℝ := fun i => min (cost P.κ i.1 i.2) 1
  let h : X → ℝ := fun i => 1 - overlap volume (P.pdf i.1)
    (fun x => P.pdf i.1 (x-i.2))
  have he (i : X) : 0 ≤ e i := le_min (cost_nonneg i.1.property.1 _ _) zero_le_one
  have hs (f : ℕ → X) (hf : Summable (h ∘ f)) : Summable (e ∘ f) := by
    have hu := P.scalar_summable hj (s := fun n => (f n).1) (t := fun n => (f n).2)
      (fun n => (f n).1.property) (fun _ => P.noise_density _) (fun _ => P.density _ _) hf
    exact Summable.of_nonneg_of_le (fun n => he (f n)) (fun n => min_le_left _ _) hu
  obtain ⟨c,hc,hu⟩ := Amplify.bound he (fun _ => min_le_right _ _)
    (fun i : X => P.overlap_nonneg_cost i.1 i.2) hs
  exact ⟨c,hc,fun s hs t => hu (⟨s,hs⟩,t)⟩

theorem translated_global_lower (hj : P.κ = 1 → P.left ≠ P.right) :
    ∃ c > 0, ∀ s ∈ Icc (0:ℝ) 1, ∀ u v : ℝ,
      c * min (cost P.κ s (u-v)) 1 ≤
        1 - overlap volume (fun x => P.pdf s (x-u)) (fun x => P.pdf s (x-v)) := by
  obtain ⟨c,hc,hu⟩ := P.overlap_global_lower hj
  refine ⟨c,hc,fun s hs u v => (hu s hs (u-v)).trans_eq ?_⟩
  unfold overlap
  congr 1
  conv_rhs => rw [← integral_add_right_eq_self _ v]
  apply integral_congr_ae
  filter_upwards with x
  rw [add_sub_cancel_right,show x+v-u = x-(u-v) by ring,mul_comm]

assert_kernel_only overlap_global_lower
assert_kernel_only translated_global_lower
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
