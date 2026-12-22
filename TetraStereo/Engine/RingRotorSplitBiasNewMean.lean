import TetraStereo.Engine.RingRotorSplitBiasNewJoint

/-! # Expected time to the ultimate minimum via nonnegative differences -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x : ℝ}

theorem minimum_nonnegative (ω : BrownianPath) : 0 ≤ minimumTime ω :=
  Real.sInf_nonneg fun _ hw => hw.1

theorem Process.minimum_mean (P : Process μ ℱ B) (hx : 0 < x) :
    Integrable minimumTime (P.law x) ∧
      (∫ ω, minimumTime ω ∂P.law x) = 1/(2*x^2) := by
  let r := fun n : ℕ => 1/((n:ℝ)+1)
  let F := fun n ω => Clock.diff (r n) (minimumTime ω)
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  have hr : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hp⟩
  have hf (n : ℕ) : Integrable (F n) (P.law x) :=
    Integrable.of_integral_ne_zero ((P.minimum_diff hx (hp n)).trans_ne (by positivity))
  have hb (n ω) : 0 ≤ F n ω := by
    have hu := minimum_nonnegative ω
    have ht := hp n
    exact le_trans (by positivity) (diff_bounds ht hu).1
  have hl : ∀ᵐ ω ∂P.law x, Tendsto (fun n => F n ω) atTop (𝓝 (minimumTime ω)) :=
    ae_of_all _ fun ω => (diff_lim (minimum_nonnegative ω)).comp hr
  have he : Tendsto (fun n => ∫ ω, F n ω ∂P.law x) atTop (𝓝 (1/(2*x^2))) := by
    have h : Tendsto (fun t => 2/(x+√(x^2+2*t))^2) (𝓝[>] (0:ℝ)) (𝓝 (1/(2*x^2))) := by
      have hv : ContinuousAt (fun t => 2/(x+√(x^2+2*t))^2) (0:ℝ) := by
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        dsimp
        positivity
      have hl' := hv.continuousWithinAt (s := Ioi 0) |>.tendsto
      simp only [mul_zero,add_zero,sqrt_sq hx.le] at hl'
      rwa [show 1/(2*x^2) = 2/(x+x)^2 by field_simp; ring]
    exact (h.comp hr).congr' (Eventually.of_forall fun n => (P.minimum_diff hx (hp n)).symm)
  have hi := integrable_limit (P.minimum_meas hx) (P.minimum_pos hx) hf hb hl he
  refine ⟨hi,tendsto_nhds_unique ?_ he⟩
  apply tendsto_integral_of_dominated_convergence minimumTime (fun n => (hf n).1) hi _ hl
  exact fun n => ae_of_all _ fun ω => (Real.norm_of_nonneg (hb n ω)).trans_le
    (diff_bounds (hp n) (minimum_nonnegative ω)).2

assert_kernel_only Process.minimum_mean
end TetraStereo.Engine.RingSaddle.Wiener
