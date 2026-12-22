import TetraStereo.Engine.RingRotorSplitMatrixGeneral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Finite second moment and exact variance after Gaussian smoothing -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

namespace Cusp
variable (P : Cusp) {F : ℝ → ℝ} {K M : ℝ}


theorem moment_two : MemLp id 2 P.law := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id,law,integrable_withDensity_iff
    (P.shape_meas 1).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (P.shape_nonneg _ _),id_eq]
  have hk : -1 < P.κ+1 := by linarith [P.small]
  have he {x : ℝ} (hx : 0 < x) : x^(P.κ+1) = x^(P.κ-1) * x^2 := by
    rw [show P.κ+1 = P.κ-1+2 by ring,rpow_add hx,rpow_two]
  rw [← integrableOn_univ,← @Iio_union_Ici _ _ (0:ℝ),integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  constructor
  · rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [Function.comp_def,neg_preimage,neg_Iio,neg_zero]
    refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_sq P.hl hk).const_mul
      (P.coefficient (-1))) (fun x hx => ?_) measurableSet_Ioi
    have hp := mem_Ioi.mp hx
    have hr : P.rate (-x) = P.left := if_pos (neg_neg_of_pos hp)
    have hc : P.coefficient (-x) = P.coefficient (-1) := by
      simp [coefficient,hr,show P.rate (-1) = P.left by simp [rate]]
    rw [he hp,shape,tangent,hc,abs_neg,abs_of_pos hp,decay,hr,one_mul,neg_sq]
    ring
  · refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_sq P.hr hk).const_mul
      (P.coefficient 1)) (fun x hx => ?_) measurableSet_Ioi
    have hp := mem_Ioi.mp hx
    have hr : P.rate x = P.right := if_neg (not_lt.mpr hp.le)
    have hc : P.coefficient x = P.coefficient 1 := by
      simp [coefficient,hr,show P.rate 1 = P.right by simp [rate]]
    rw [he hp,shape,tangent,hc,abs_of_pos hp,decay,hr,one_mul]
    ring

theorem second {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {s : ℝ} (hx : Measurable X) (hm : μ.map X = P.noise s) :
    MemLp X 2 μ ∧ variance X μ = variance id P.law + s^2 := by
  haveI := P.normalized hx hm
  have hg : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  have hf := P.moment_two
  have hy : Measurable (fun p : ℝ × ℝ => p.1+s*p.2) := by fun_prop
  constructor
  · have he : MemLp id 2 (μ.map X) := by
      rw [hm,noise,memLp_map_measure_iff aestronglyMeasurable_id hy.aemeasurable]
      exact (hf.comp_fst _).add ((hg.const_mul s).comp_snd _)
    exact he.comp_of_map hx.aemeasurable
  rw [← variance_id_map hx.aemeasurable,hm,noise,
    variance_map measurable_id.aemeasurable hy.aemeasurable]
  have he := variance_add_prod hf (hg.const_mul s)
  rw [variance_const_mul,variance_id_gaussianReal,NNReal.coe_one,mul_one] at he
  exact he

assert_kernel_only moment_two
assert_kernel_only second
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
