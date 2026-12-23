import TetraStereo.Engine.RingRotorSplitBiasNewPCoefficient

/-! # Simultaneously shifting one bath component at every real amplitude -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Vary
open Spectral
open Inverse (Pair infoAt info_pos)
open Launch (Bath stream)
variable (S : ℕ → Pair) (i : ℕ)

open Launch (join normal)

def fit (p : Bath × ℝ) (y : ℝ) : Bath := join ((p.2,y),p.1)

theorem fit_law : MeasurePreserving (Function.uncurry fit)
    ((stream.prod normal).prod normal) stream := by
  have hj : MeasurePreserving Launch.join ((normal.prod normal).prod stream) stream :=
    ⟨Launch.join_meas,Launch.fresh⟩
  exact hj.comp ((Measure.measurePreserving_swap (μ := stream) (ν := normal.prod normal)).comp
    (measurePreserving_prodAssoc stream normal normal))

theorem shared_shift : ∃ A : Set Bath, (∀ᵐ ω ∂stream, ω ∈ A) ∧
    ∀ p x y, fit p x ∈ A → fit p y ∈ A → ∀ t,
      fullPath S i (fit p x) t - fullPath S i (fit p y) t = influence S i t * (x-y) := by
  choose r hr he using fun t : ℚ => approx_limit S i t
  let A := {ω : Bath | ∀ t : ℚ, Tendsto
    (fun n => raw S (noise t) i (r t n+1) ω / √(infoAt S i (noise t))) atTop
      (𝓝 (fullPath S i ω t))}
  refine ⟨A,ae_all_iff.mpr he,?_⟩
  intro p x y hx hy
  have h (t : ℚ) :
      fullPath S i (fit p x) t - fullPath S i (fit p y) t = influence S i t * (x-y) := by
    apply tendsto_nhds_unique_of_eventuallyEq ((hx t).sub (hy t))
      (((coefficient_limit S i t).comp (hr t)).mul_const (x-y))
    refine Eventually.of_forall fun n => ?_
    simp only [fit,Function.comp_apply,raw_step,show ∀ x y z, join ((x,y),z) 0 =
      (x,y) from fun _ _ _ => rfl,show ∀ x y z, Launch.rest (join ((x,y),z)) = z from
      fun _ _ _ => rfl]
    ring
  have H := Continuous.ext_on (Rat.denseRange_cast (𝕜 := ℝ))
    ((fullPath S i (fit p x)).continuous.sub (fullPath S i (fit p y)).continuous)
    ((influence_cont S i).mul (continuous_const (y := x-y)))
    (show EqOn _ _ (range ((↑) : ℚ → ℝ)) from by
      rintro _ ⟨q,rfl⟩
      exact h q)
  exact congrFun H

assert_kernel_only fit_law
assert_kernel_only shared_shift
end TetraStereo.Engine.RingSaddle.Vary
