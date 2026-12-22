import TetraStereo.Engine.RingRotorSplitBiasNewTurnLoss

/-! # Ordinary expectation of the total normalized curvature -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

theorem Process.loss_integral (P : Process μ ℱ B) (hx : 0 < x) :
    Integrable (curveCost x) (P.law x) ∧
      (∫ ω, curveCost x ω ∂P.law x) = infoNumber - 1 := by
  have hm : AEMeasurable (curveCost x) (P.law x) := by
    have hm (n) := ((turnLoss_meas x).comp (P.allTurn_meas n)).ennreal_ofReal
    apply (Measurable.ennreal_tsum hm).ennreal_toReal.aemeasurable.congr
    filter_upwards [P.allTurn_list hx] with ω hw
    rw [curveCost,← hw.2,tsum_range _ hw.1,
      ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    apply tsum_congr
    intro n
    have hr : allTurn n ω ∈ switches ω := by
      rw [← hw.2]
      exact mem_range_self n
    exact ENNReal.toReal_ofReal (turnLoss_bounds hx hr.1).1
  have hn : ∀ᵐ ω ∂P.law x, 0 ≤ curveCost x ω := ae_of_all _ fun _ =>
    tsum_nonneg (fun r => (turnLoss_bounds hx r.property.1).1)
  have hi : Integrable (curveCost x) (P.law x) :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
      ((P.loss_mass hx).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hi.1,P.loss_mass hx,
    ENNReal.toReal_ofReal (sub_pos.mpr info_gt).le]

theorem Process.curvature_integral (P : Process μ ℱ B) (hx : 0 < x) :
    (∫ ω, (1+curveCost x ω)/x^2 ∂P.law x) = infoNumber/x^2 := by
  obtain ⟨hi,he⟩ := P.loss_integral hx
  rw [integral_div,integral_add (integrable_const _) hi,integral_const,probReal_univ,
    one_smul,he,add_sub_cancel]

assert_kernel_only Process.loss_integral
assert_kernel_only Process.curvature_integral
end TetraStereo.Engine.RingSaddle.Wiener
