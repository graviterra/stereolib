import TetraStereo.Engine.RingRotorSplitBoostVector

/-! # Full path independence of longitudinal and transverse baths -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Boost
open Launch.FiniteShift Cluster

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ → Ω → K → ℝ} {a : K → ℝ}

def transverse (a : K → ℝ) (W : ℝ → Ω → K → ℝ) (ω : Ω) (t : ℝ) (i : K) :=
  W t ω i - a i * longitudinal a W t ω

namespace Isotropic
variable (H : Isotropic μ W)
include H

theorem independent (ha : energy a = 1) :
    IndepFun (history (longitudinal a W)) (transverse a W) μ := by
  let X := fun t => longitudinal a W (max t 0)
  let Y := fun p : ℝ × K => fun ω => transverse a W ω p.1 p.2
  let F := Sum.elim (fun t => max t 0) (fun p : ℝ × K => p.1)
  let L : ℝ ⊕ (ℝ × K) → (K → ℝ) →L[ℝ] ℝ :=
    Sum.elim (fun _ => linear a) (fun p =>
      ContinuousLinearMap.proj p.2 - a p.2 • linear a)
  have hg : IsGaussianProcess (Sum.elim X Y) μ := by
    have H' := (H.gaussian.comp_right F).comp_left L
    have he : Sum.elim X Y = fun t ω => L t ((W ∘ F) t ω) := by
      funext t ω
      cases t <;> rfl
    rwa [he]
  have h := H.longitudinal_brownian ha
  have hm (p) : Measurable (Y p) :=
    ((measurable_pi_apply p.2).comp (H.meas p.1)).sub ((h.meas p.1).const_mul _)
  have he (t p) : covariance (X t) (Y p) μ = 0 := by
    change covariance (longitudinal a W (max t 0))
      ((fun ω => W p.1 ω p.2) - (fun ω => a p.2 * longitudinal a W p.1 ω)) μ = 0
    rw [covariance_sub_right (h.lp _) (H.lp _ _) ((h.lp _).const_mul _),
      H.projected_cov,covariance_const_mul_right,h.cov,sub_self]
  have hi := uncorrelated hg (fun t => h.meas _) hm he
  exact hi.comp measurable_id (show Measurable (fun z : ℝ × K → ℝ => fun t i => z (t,i))
    from measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun i => measurable_pi_apply _)

assert_kernel_only independent
end Isotropic

end TetraStereo.Engine.RingSaddle.Boost
