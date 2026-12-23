import TetraStereo.Engine.RingRotorSplitDonskerApprox

/-! # The full polygon is approximable in probability by fixed-block interpolation -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Width
open SplitExit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v K h L : ℝ}

local instance dRareM : MeasurableSpace C(Interval,ℝ) := borel _
local instance dRareB : BorelSpace C(Interval,ℝ) := ⟨rfl⟩

lemma fine_meas (hx : ∀ i, Measurable (X i)) (v : ℝ) (n : ℕ) :
    Measurable (fine X v n) := by
  apply (continuous_polygon n).measurable.comp
  exact measurable_pi_lambda _ fun j =>
    (Finset.measurable_fun_sum _ (fun i _ => hx i)).div_const _

lemma coarse_meas (hx : ∀ i, Measurable (X i)) (v : ℝ) (m n : ℕ) :
    Measurable (coarse X v m n) := by
  apply (continuous_polygon m).measurable.comp
  exact measurable_pi_lambda _ fun j =>
    (Finset.measurable_fun_sum _ (fun i _ => hx i)).div_const _

theorem WalkLaw.rare (H : WalkLaw μ X K) :
    ∀ ε > 0, ∀ δ > 0, ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      μ.real {ω | ε < dist (fine X (variance (X 0) μ) n ω)
        (coarse X (variance (X 0) μ) m n ω)} ≤ δ := by
  let v := variance (X 0) μ
  intro ε he δ hd
  have htop := tendsto_const_div_atTop_nhds_zero_nat (16*K^4/((ε/2)^4*v^2))
  filter_upwards [eventually_gt_atTop 0,htop.eventually (gt_mem_nhds hd)] with m hm hsmall
  filter_upwards [eventually_gt_atTop 0,
    (Nat.tendsto_div_const_atTop hm.ne').eventually (eventually_ge_atTop (m+2))] with n hn hl
  refine (measureReal_mono ?_).trans ((bad_bound H.clock hm hn (half_pos he)).trans hsmall.le)
  intro ω hw
  by_contra hg
  exact (show ε < _ from hw).not_ge
    (by simpa only [mul_div_cancel₀ ε two_ne_zero] using
      approximation hm hn hl H.positive (half_pos he) hg)

assert_kernel_only WalkLaw.rare
end TetraStereo.Engine.RingSaddle.Width
