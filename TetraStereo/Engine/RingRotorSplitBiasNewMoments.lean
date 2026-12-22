import TetraStereo.Engine.RingRotorSplitBiasNewDiagonal

/-! # Score moments directly from nonnegative differences -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x : ℝ}

theorem Process.combined_meas (P : Process μ ℱ B) (hx : 0 < x) :
    AEMeasurable (combined x) (P.law x) :=
  (offset_seen.mono P.whole_sub le_rfl).aemeasurable.add
    (aemeasurable_const.mul (P.minimum_meas hx))

theorem Process.combined_pos (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, 0 ≤ combined x ω := by
  filter_upwards [P.offset_nonneg hx,P.minimum_pos hx] with ω hh hp
  exact add_nonneg hh (mul_nonneg hx.le hp)

theorem Process.combined_square (P : Process μ ℱ B) (hx : 0 < x) :
    Integrable (fun ω => combined x ω ^ 2) (P.law x) ∧
      (∫ ω, combined x ω ^ 2 ∂P.law x) = 5/(2*x^2) := by
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  let F := fun n ω => Clock.diff (r n) (combined x ω)^2
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  have hr : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hp⟩
  have hf (n : ℕ) : Integrable (F n) (P.law x) := by
    have hm : AEMeasurable (F n) (P.law x) :=
      ((aemeasurable_const.sub ((aemeasurable_const.mul
        (P.combined_meas hx)).neg.exp)).div_const _).pow_const _
    apply Integrable.of_bound hm.aestronglyMeasurable ((1/r n)^2)
    filter_upwards [P.combined_pos hx] with ω hw
    have he := (diff_bounds (hp n) hw).1
    have hn : 0 ≤ Clock.diff (r n) (combined x ω) := le_trans (by have := hp n; positivity) he
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hn (div_le_div_of_nonneg_right
      (sub_le_self _ (exp_pos _).le) (hp n).le) 2
  have hl : ∀ᵐ ω ∂P.law x, Tendsto (fun n => F n ω) atTop (𝓝 (combined x ω ^ 2)) :=
    (P.combined_pos hx).mono fun _ hw => ((diff_lim hw).comp hr).pow 2
  have he : Tendsto (fun n => ∫ ω, F n ω ∂P.law x) atTop (𝓝 (5/(2*x^2))) :=
    ((diagonal_square hx).comp hr).congr' (Eventually.of_forall fun n =>
      (P.diagonal_sq hx (hp n)).symm)
  have hi := integrable_limit ((P.combined_meas hx).pow_const 2) (ae_of_all _ fun _ => sq_nonneg _)
    hf (fun _ _ => sq_nonneg _) hl he
  refine ⟨hi,tendsto_nhds_unique ?_ he⟩
  apply tendsto_integral_of_dominated_convergence _ (fun n => (hf n).1) hi _ hl
  intro n
  filter_upwards [P.combined_pos hx] with ω hw
  have ht := hp n
  have hu := diff_bounds ht hw
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_trans (by positivity) hu.1) hu.2 2

theorem Process.combined_mean (P : Process μ ℱ B) (hx : 0 < x) :
    Integrable (combined x) (P.law x) ∧
      (∫ ω, combined x ω ∂P.law x) = 1/x := by
  have hh := (memLp_two_iff_integrable_sq (P.combined_meas hx).aestronglyMeasurable).mpr
    (P.combined_square hx).1
  have hi := hh.integrable (by norm_num)
  have he := (diagonal_derivative hx).continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
  rw [diagonal_zero hx] at he
  refine ⟨hi,tendsto_nhds_unique ?_ he⟩
  have hl : Tendsto (fun s => ∫ ω, Clock.diff s (combined x ω) ∂P.law x) (𝓝[>] 0)
      (𝓝 (∫ ω, combined x ω ∂P.law x)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi
      ((P.combined_pos hx).mono fun _ hw => diff_lim hw)
    · exact Eventually.of_forall fun s => ((aemeasurable_const.sub
        (aemeasurable_const.mul (P.combined_meas hx)).neg.exp).div_const s).aestronglyMeasurable
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [P.combined_pos hx] with ω hw
    have hs' : 0 < s := hs
    have h := diff_bounds hs' hw
    exact (Real.norm_of_nonneg (le_trans (by positivity) h.1)).trans_le h.2
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs using P.diagonal_diff hx hs

assert_kernel_only Process.combined_square
assert_kernel_only Process.combined_mean
end TetraStereo.Engine.RingSaddle.Wiener
