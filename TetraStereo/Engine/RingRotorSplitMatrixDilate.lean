import TetraStereo.Engine.RingRotorSplitMatrixMoment

/-! # Exact change of variables and convergence of smoothed tests -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

namespace Cusp
variable (P : Cusp) {F : ℝ → ℝ} {K M : ℝ}


def layer (F : ℝ → ℝ) (h u : ℝ) :=
  ∫ p, P.observed F h u p ∂(volume : Measure ℝ).prod (gaussianReal 0 1)

lemma observed_integrable (hf : Continuous F) (hs : HasCompactSupport F) (h u : ℝ) :
    Integrable (P.observed F h u) ((volume : Measure ℝ).prod (gaussianReal 0 1)) := by
  obtain ⟨M,_,hM⟩ := test_bound hf hs
  exact (P.major_integrable |u| M).mono' (P.observed_meas hf h u).aestronglyMeasurable
    (Eventually.of_forall (P.observed_bound hM le_rfl h))

lemma observed_limit (hf : Continuous F)
    {h u : ℕ → ℝ} {r : ℝ} (hh : Tendsto h atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 r)) (p : ℝ × ℝ) :
    Tendsto (fun n => P.observed F (h n) (u n) p) atTop (𝓝 (P.observed F 0 r p)) := by
  have hv : Tendsto (fun n => exp (-P.rate p.1 * (h n*p.1)^2)) atTop
      (𝓝 (exp (-P.rate p.1 * ((0:ℝ)*p.1)^2))) :=
    (((hh.mul_const p.1).pow 2).const_mul (-P.rate p.1)).rexp
  have he : Tendsto (fun n => F (p.1 + u n*p.2)) atTop (𝓝 (F (p.1 + r*p.2))) :=
    (hf.tendsto (p.1 + r*p.2)).comp ((hu.mul_const p.2).const_add p.1)
  unfold observed shape decay
  exact (hv.const_mul (P.tangent p.1)).mul he

theorem layer_limit (hf : Continuous F) (hs : HasCompactSupport F)
    {h u : ℕ → ℝ} {r : ℝ} (hh : Tendsto h atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 r)) :
    Tendsto (fun n => P.layer F (h n) (u n)) atTop (𝓝 (P.layer F 0 r)) := by
  obtain ⟨M,_,hM⟩ := test_bound hf hs
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hu)
  have hub n : |u n| ≤ K := hK _ (mem_range_self n)
  unfold layer
  exact tendsto_integral_of_dominated_convergence
    (F := fun n => P.observed F (h n) (u n)) (f := P.observed F 0 r)
    (μ := (volume : Measure ℝ).prod (gaussianReal 0 1)) (P.major K M)
    (fun n => (P.observed_meas hf (h n) (u n)).aestronglyMeasurable) (P.major_integrable K M)
    (fun n => Eventually.of_forall (P.observed_bound hM (hub n) (h n)))
    (Eventually.of_forall (P.observed_limit hf hh hu))

theorem dilate {h : ℝ} (hh : 0 < h) (F : ℝ → ℝ) (s z : ℝ) :
    (∫ x, F ((x+s*z)/h) ∂P.law) / h^P.κ =
      ∫ y, P.observed F h (s/h) (y,z) := by
  rw [law,integral_withDensity_eq_integral_toReal_smul
    (P.shape_meas 1).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (P.shape_nonneg _ _),smul_eq_mul]
  let g := fun x => P.shape 1 x * F ((x+s*z)/h)
  have hg := Measure.integral_comp_mul_left g h
  rw [abs_of_pos (inv_pos.mpr hh),smul_eq_mul] at hg
  have he : (∫ y, g (h*y)) = (h^P.κ / h) * ∫ y, P.observed F h (s/h) (y,z) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    have ht : (h*y+s*z)/h = y+s/h*z := by field_simp
    simp only [g,observed,ht,P.scale hh]
    ring
  rw [hg] at he
  change (∫ x, g x) / h^P.κ = _
  have hp := rpow_pos_of_pos hh P.κ
  field_simp at he ⊢
  linarith

assert_kernel_only dilate
assert_kernel_only layer_limit
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
