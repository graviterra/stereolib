import TetraStereo.Engine.RingRotorSplitMatrixWindow

/-! # Small pathwise remainders survive subsequential weighted averaging -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {w : ℕ → ℝ} {C : ℝ}


lemma negligible {G E δ : ℕ → ℝ} {p : ℕ → ℕ} {b : ℝ}
    (hw : ∀ n, 0 < w n) (hd : ¬ Summable w) (hp : Tendsto p atTop atTop)
    (hg : ∀ n, 0 ≤ G n)
    (ht : Tendsto (fun n => total G (p n) / total w (p n)) atTop (𝓝 b))
    (h₀ : ∀ n, 0 ≤ δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, |E n| ≤ δ n * G n) :
    Tendsto (fun n => total E (p n) / total w (p n)) atTop (𝓝 0) := by
  let W := fun n => w n + G n
  have h₁ n : 0 < W n := add_pos_of_pos_of_nonneg (hw n) (hg n)
  have h₂ : ¬ Summable W := fun hs => hd (Summable.of_nonneg_of_le
    (fun n => (hw n).le) (fun n => le_add_of_nonneg_right (hg n)) hs)
  have h₃ : Tendsto (fun n => E n / W n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hδ (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [he] with n hn
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (h₁ n),div_le_iff₀ (h₁ n)]
    exact hn.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hw n).le) (h₀ n))
  have hh := ((prefix_ratio h₁ h₂ h₃).comp hp).mul (ht.const_add 1)
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with n hn
  have hA : 0 < total w (p n) := sum_pos (fun j _ => hw j) (nonempty_range_iff.mpr hn.ne')
  have hB : 0 < total W (p n) := sum_pos (fun j _ => h₁ j) (nonempty_range_iff.mpr hn.ne')
  have he' : 1 + total G (p n) / total w (p n) = total W (p n) / total w (p n) := by
    unfold total at hA
    unfold total W
    rw [sum_add_distrib,add_div,div_self hA.ne']
  rw [Function.comp_apply,he']
  exact div_mul_div_cancel₀ hB.ne'

assert_kernel_only negligible
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
