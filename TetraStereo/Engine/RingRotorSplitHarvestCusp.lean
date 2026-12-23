import TetraStereo.Engine.RingRotorSplitHarvestLatent

/-! # The latent unsmoothed cusp row dominates a white row -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
open GaussianBound
open Split.Storage (unpack refresh refresh_meas nearest nearest_meas white_row)
open Split.Storage.Device (resample putRow put_meas earned waiting wait_eq waiting_meas spending
  close_grid mass cube cube_spending)

variable {μ : Measure (Bath (Fin 2))} [IsProbabilityMeasure μ]

variable (P : Robust.Cusp) [IsProbabilityMeasure P.law]

theorem cusp_dominates : white (Fin 2) ≪ Measure.pi (fun _ : Fin 2 => P.law) := by
  have h : gaussianReal 0 1 ≪ P.law := by
    refine (gaussianReal_absolutelyContinuous 0 one_ne_zero).trans
      (withDensity_absolutelyContinuous' (P.shape_meas 1).aemeasurable.ennreal_ofReal ?_)
    filter_upwards [Set.countable_singleton (0:ℝ) |>.ae_notMem (volume : Measure ℝ)] with x hx
    have hx' : x ≠ 0 := hx
    exact (ENNReal.ofReal_pos.mpr (mul_pos
      (mul_pos (P.coefficient_pos x) (Real.rpow_pos_of_pos (abs_pos.mpr hx') _))
      (Real.exp_pos _))).ne'
  have hh := (h.prod h).map (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable
  rw [(MeasurePreserving.symm _ (measurePreserving_finTwoArrow (gaussianReal 0 1))).map_eq,
    (MeasurePreserving.symm _ (measurePreserving_finTwoArrow P.law)).map_eq] at hh
  rw [white,Measure.infinitePi_eq_pi]
  exact hh

def smoothRow (s : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 2) :=
  z.1 i + s * z.2 i

theorem smooth_law (s : ℝ) :
    ((Measure.pi (fun _ : Fin 2 => P.law)).prod (white (Fin 2))).map (smoothRow s) =
      Measure.pi (fun _ : Fin 2 => P.noise s) := by
  have h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 2)
    (fun _ => P.law) (fun _ => gaussianReal 0 1)
  rw [white,Measure.infinitePi_eq_pi,← h.map_eq,Measure.map_map
    (by unfold smoothRow; fun_prop) h.measurable]
  exact Measure.pi_map_pi (μ := fun _ : Fin 2 => P.law.prod (gaussianReal 0 1))
    (f := fun _ (z : ℝ × ℝ) => z.1+s*z.2) (fun _ => by fun_prop)

assert_kernel_only cusp_dominates
assert_kernel_only smooth_law
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint.Panel
