import TetraStereo.Engine.RingRotorSplitMatrixPdf
import TetraStereo.Engine.RingRotorSplitAffinityDichotomy

/-! # Exact density identities for all translations of smoothed cusp kicks -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


variable [IsProbabilityMeasure P.law]
open Affinity

theorem average (s : ℝ) (A : Set ℝ) (ha : MeasurableSet A) :
    (P.noise s).real A = ∫ x in A, P.pdf s x := by
  let f := fun p : ℝ × ℝ => p.1 + s*p.2
  have hf : Measurable f := by unfold f; fun_prop
  let W := fun p : ℝ × ℝ => gaussianPDFReal 0 1 p.2 * P.shape 1 (p.1-s*p.2)
  have hW : Integrable W (volume.prod volume) := P.shape_piece.fused normal_piece s
  have hr : Integrable ((Prod.fst ⁻¹' A).indicator W) (volume.prod volume) :=
    hW.indicator (measurable_fst ha)
  have hl : Integrable ((f ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ)) (P.law.prod (gaussianReal 0 1)) := (integrable_const (μ:= P.law.prod (gaussianReal 0 1)) (1:ℝ)).indicator (hf ha)
  rw [noise,map_measureReal_apply hf ha,← integral_indicator_one (hf ha),
    integral_prod_symm _ hl,← integral_indicator ha]
  have hE : (∫ x, A.indicator (P.pdf s) x) =
      ∫ p, (Prod.fst ⁻¹' A).indicator W p ∂volume.prod volume := by
    rw [integral_prod _ hr]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ A <;> simp [Set.indicator,Set.mem_preimage,hx,pdf,blend,W]
  rw [hE,integral_prod_symm _ hr,gaussianReal_of_var_ne_zero 0 one_ne_zero,
    show gaussianPDF 0 1 = fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x) by rfl,
    integral_withDensity_eq_integral_toReal_smul normal_piece.meas.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (normal_piece.pos _),smul_eq_mul,law,
    integral_withDensity_eq_integral_toReal_smul (P.shape_meas 1).ennreal_ofReal (by simp),
    ← integral_const_mul]
  conv_rhs => rw [← integral_add_right_eq_self _ (s*z)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x+s*z ∈ A <;> simp [Set.indicator,Set.mem_preimage,f,W,hx,ENNReal.toReal_ofReal
    (P.shape_nonneg _ _)]

theorem noise_density (s : ℝ) : Density volume (P.noise s) (P.pdf s) := by
  have hp := P.pdf_piece s
  refine ⟨hp.meas,hp.pos,P.pdf_positive s,hp.int,?_⟩
  haveI : IsProbabilityMeasure (P.noise s) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  ext A ha
  rw [Affinity.density hp.int hp.pos ha,← P.average s A ha,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem density (s t : ℝ) : Density volume
    ((P.noise s).map (fun x => t+x)) (fun x => P.pdf s (x-t)) := by
  have hp := P.pdf_piece s
  have hn := P.noise_density s
  have hi := hp.int.comp_sub_right t
  have hm : Measurable (fun x => t+x) := by fun_prop
  have hh : ∀ᵐ x : ℝ, 0 < P.pdf s (x-t) :=
    (measurePreserving_sub_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae hn.positive
  refine ⟨hp.meas.comp (by fun_prop),fun _ => hp.pos _,hh,hi,?_⟩
  ext A ha
  rw [Measure.map_apply hm ha,hn.law,Affinity.density hp.int hp.pos (hm ha),
    Affinity.density hi (fun _ => hp.pos _) ha,← integral_indicator (hm ha),← integral_indicator ha]
  congr 1
  conv_rhs => rw [← integral_add_right_eq_self _ t]
  apply integral_congr_ae
  filter_upwards with x
  have he : x ∈ (fun y => t+y) ⁻¹' A ↔ x+t ∈ A := by change t+x ∈ A ↔ _; rw [add_comm t]
  simp only [Set.indicator,add_sub_cancel_right]
  split_ifs with a b b <;> first | rfl | exact absurd (he.mp a) b | exact absurd (he.mpr b) a

assert_kernel_only noise_density
assert_kernel_only density
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
