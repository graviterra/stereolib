import TetraStereo.Engine.RingRotorSplitMatrixDilate

/-! # Scaled compact tests at arbitrary finite relative smoothing -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust

namespace Cusp
variable (P : Cusp) {F : ℝ → ℝ} {K M : ℝ}


def noise (s : ℝ) : Measure ℝ :=
  (P.law.prod (gaussianReal 0 1)).map (fun p => p.1 + s*p.2)

lemma unsmoothed (hf : Continuous F) (hs : HasCompactSupport F) :
    P.layer F 0 0 = ∫ y, P.tangent y * F y := by
  rw [layer,integral_prod_symm _ (P.observed_integrable hf hs _ _)]
  simp [observed,shape,decay]

variable [IsProbabilityMeasure P.law]

theorem scaled {h : ℝ} (hh : 0 < h) (hf : Continuous F) (hs : HasCompactSupport F) (s : ℝ) :
    (∫ x, F (x/h) ∂P.noise s) / h^P.κ = P.layer F h (s/h) := by
  let g := fun p : ℝ × ℝ => F ((p.1+s*p.2)/h)
  have hg : Integrable g (P.law.prod (gaussianReal 0 1)) := by
    obtain ⟨A,hA⟩ := isBounded_iff_forall_norm_le.mp (hs.isCompact_range hf).isBounded
    exact ((integrable_const A).mono' (by unfold g; fun_prop)
      (Eventually.of_forall fun p => hA _ (mem_range_self _)))
  rw [noise,integral_map (by fun_prop) (by fun_prop)]
  change (∫ p, g p ∂P.law.prod (gaussianReal 0 1)) / h^P.κ = _
  rw [integral_prod_symm _ hg,← integral_div,layer,
    integral_prod_symm _ (P.observed_integrable hf hs _ _)]
  exact integral_congr_ae (Eventually.of_forall (P.dilate hh F s))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ} {s h : ℕ → ℝ}

theorem scaled_limit {r : ℝ} (hx : ∀ n, Measurable (X n))
    (hm : ∀ n, μ.map (X n) = P.noise (s n))
    (hp : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hu : Tendsto (fun n => s n / h n) atTop (𝓝 r)) (hf : Continuous F) (hs : HasCompactSupport F) :
    Limit μ (fun n u => X n u / h n) (fun n => h n ^ P.κ) F (P.layer F 0 r) := by
  apply (P.layer_limit hf hs hh hu).congr
  intro n
  rw [← P.scaled (hp n) hf hs,← hm n,integral_map (hx n).aemeasurable (by fun_prop)]

assert_kernel_only scaled_limit
assert_kernel_only unsmoothed
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
