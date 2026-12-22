import TetraStereo.Engine.RingRotorSplitMatrixStream
import TetraStereo.Engine.RingRotorSplitDirectionCusp

/-! # The entire observation law and one good event for all shifts simultaneously -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
namespace Cusp

variable (P : Cusp)


open Power Directions
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {s : ℕ → ℝ}
    (hj : P.κ = 1 → P.left ≠ P.right)
    (hx : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hm : ∀ n, μ.map (X n) = P.noise (s n))
    (hs : ∀ n, 0 ≤ s n) (hS : ∀ n, s n ≤ 1)
include hj hx hi hm hs hS

theorem classification {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : ℕ → E →L[ℝ] ℝ) :
    let K := shifts (fun n => (b n).toLinearMap) hs P.small.le P.large.le
    let Q := fun v => μ.map (fun ω => Directions.observed X b ω v)
    (∀ v w, (v-w ∈ K → Q v ≪ Q w ∧ Q w ≪ Q v) ∧
      (v-w ∉ K → Q v ⟂ₘ Q w)) ∧
    ∃ D : (ℕ → ℝ) → Kᗮ, Measurable D ∧
      ∀ᵐ ω ∂μ, ∀ v, D (Directions.observed X b ω v) = Kᗮ.orthogonalProjection v := by
  intro K Q
  refine ⟨fun v w => ⟨?_,singular P hj hx hi hm hs hS b v w⟩,
    recovery P hj hx hi hm hs hS b⟩
  intro h
  change Summable (fun n => cost P.κ (s n) (b n (v-w))) at h
  simp only [map_sub] at h
  exact P.equivalent hx hi hm hs (fun n => b n v) (fun n => b n w) h

assert_kernel_only classification
end Cusp
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Robust
