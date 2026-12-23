import TetraStereo.Engine.RingRotorSplitMatrixCurveLaw
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Measurability of Gaussian panels from measurable covariance entries -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Spectral
open Launch (Bath)
open TetraStereo.Engine.RingSaddle.Profile (energy)
open TetraStereo.Engine.RingSaddle.Profile.Block (tail covers tail_eval)
variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι]

theorem weakly_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : X → ProbabilityMeasure (ι → ℝ)}
    (h : Continuous P) : Measurable (fun x => (P x : Measure (ι → ℝ))) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen ?_
  intro A hA
  refine measurable_of_Ioi fun r => IsOpen.measurableSet ?_
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hb := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h.tendsto x)
    (show IsOpen A from hA)
  exact eventually_lt_of_lt_liminf ((show r < (P x : Measure _) A from hx).trans_le hb)

theorem gaussian_measurable {P : Ω → ProbabilityMeasure (ι → ℝ)} {K : Ω → ι → ι → ℝ}
    (hp : ∀ ω, Gaussian (P ω) (K ω)) (hd : ∀ ω i, K ω i i = 1)
    (hk : Measurable K) : Measurable (fun ω => (P ω : Measure (ι → ℝ))) := by
  let Q : range K → ProbabilityMeasure (ι → ℝ) := fun y => P y.property.choose
  have hq (y : range K) : Gaussian (Q y) y.val := by
    simpa only [y.property.choose_spec] using hp y.property.choose
  have hh (y : range K) (i : ι) : y.val i i = 1 :=
    (congrArg (fun p : ι → ι → ℝ => p i i) y.property.choose_spec).symm.trans (hd _ i)
  have hc : Continuous Q := by
    apply continuous_iff_seqContinuous.mpr
    intro x y hxy
    exact convergence (fun n => hq (x n)) (hq y) (fun n => hh (x n))
      (fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (continuous_subtype_val.continuousAt.tendsto.comp hxy) i) j)
  have he : P = Q ∘ rangeFactorization K := by
    funext ω
    exact tendsto_nhds_unique (f := fun _ : ℕ => P ω) tendsto_const_nhds
      (convergence (fun _ => hp ω) (hq (rangeFactorization K ω)) (fun _ => hd ω)
        (fun _ _ => tendsto_const_nhds))
  rw [he]
  exact (weakly_measurable hc).comp hk.rangeFactorization

assert_kernel_only gaussian_measurable
end TetraStereo.Engine.RingSaddle.Vary.Anchor
