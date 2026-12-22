import TetraStereo.Engine.RingRotorSplitBiasNewDerivative

/-! # A common integrable square bound on the local difference quotients -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

variable {b : ℝ} {ω : BrownianPath}


theorem root_quotient_le (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (ho : 0 ≤ shortfall ω) (hb : 0 < b) (hx : x ∈ Icc b a) (hy : y ∈ Icc b a)
    (hne : y ≠ x) :
    ‖(curveRoot b ω y - curveRoot b ω x)/(y-x)‖ ≤ envelope b a ω := by
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  apply (convex_Icc b a).norm_image_sub_le_of_norm_deriv_le _ _ hx hy
  · intro z hz
    exact (root_prime hs b (hb.trans_le hz.1)).differentiableAt
  · intro z hz
    rw [(root_prime hs b (hb.trans_le hz.1)).deriv]
    exact rootSlope_le hs ho hb hz

theorem Process.shortfall_nonneg (P : Process μ ℱ B) (hb : 0 < b) :
    ∀ᵐ ω ∂P.law b, 0 ≤ shortfall ω := by
  filter_upwards [P.offset_eq hb,P.offset_nonneg hb] with ω he hh
  exact he ▸ hh

theorem Process.envelope_mem (P : Process μ ℱ B) (hb : 0 < b) (a : ℝ) :
    MemLp (envelope b a) 2 (P.law b) := by
  have hh : MemLp (fun ω => curveScore ω b) 2 (P.law b) := by
    refine (P.curveScore_L2 hb b).ae_eq ?_
    filter_upwards [P.full_square hb] with ω hs
    exact (curveLog_derivative hs b hb).deriv
  have hc : MemLp (fun _ : BrownianPath => 1/b) 2 (P.law b) := memLp_const _
  have ha := hh.norm
  simp only [Real.norm_eq_abs] at ha
  exact (hc.add ((hc.add ha).const_mul (a/b))).const_mul (√(a/b))

theorem Process.rootDerivative_mem (P : Process μ ℱ B) (hb : 0 < b) (hx : b ≤ x) :
    MemLp (P.rootDerivative b x) 2 (P.curveLaw b) := by
  have hm := (rangeCurve_meas.mono P.whole_sub le_rfl)
  rw [curveLaw,memLp_map_measure_iff (P.rootDerivative_meas b x).aestronglyMeasurable hm.aemeasurable]
  refine (P.envelope_mem hb x).mono' ((P.rootDerivative_meas b x).comp hm).aestronglyMeasurable ?_
  filter_upwards [P.full_square hb,P.shortfall_nonneg hb,P.rootDerivative_ae hb (hb.trans_le hx)]
    with ω hs ho he
  rw [Function.comp_apply,he]
  exact rootSlope_le hs ho hb ⟨hx,le_rfl⟩

assert_kernel_only root_quotient_le
assert_kernel_only Process.envelope_mem
assert_kernel_only Process.rootDerivative_mem
end TetraStereo.Engine.RingSaddle.Wiener
