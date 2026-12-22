import TetraStereo.Engine.RingRotorSplitDirectionDecode
import TetraStereo.Engine.RingRotorSplitMatrixFull

/-! # Vector recovery for the two-sided power density from scalar robust readout -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Directions

open Power MatrixLaunch.Model.Robust

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {b : ℕ → E →L[ℝ] ℝ} {s : ℕ → ℝ} {κ : ℝ}

open scoped InnerProductSpace

variable [IsProbabilityMeasure μ] (P : Cusp) (hj : P.κ = 1 → P.left ≠ P.right)
    (hx : ∀ n, Measurable (X n)) (hi : iIndepFun X μ)
    (hm : ∀ n, μ.map (X n) = P.noise (s n)) (hs : ∀ n, 0 ≤ s n)
    (hS : ∀ n, s n ≤ 1)
include hj hx hi hm hs hS

theorem scalar : ScalarTests μ X s P.κ := by
  intro j hj' d hd
  obtain ⟨i,hmi,_,hu⟩ := P.full (s := s ∘ j) (X := X ∘ j) hj (fun n => hx (j n))
    (hi.precomp (g := j) hj'.injective) (fun n => hm (j n)) hd (fun n => hs (j n))
    (fun n => hS (j n))
  exact ⟨i,hmi,hu⟩

theorem recovery (b : ℕ → E →L[ℝ] ℝ) :
    let K := shifts (fun n => (b n).toLinearMap) hs P.small.le P.large.le
    ∃ D : (ℕ → ℝ) → Kᗮ, Measurable D ∧
      ∀ᵐ ω ∂μ, ∀ v, D (observed X b ω v) = Kᗮ.orthogonalProjection v :=
  universal (scalar P hj hx hi hm hs hS) hs P.small.le P.large.le b

theorem singular (b : ℕ → E →L[ℝ] ℝ) (v w : E)
    (hd : ¬ Summable (fun n => cost P.κ (s n) (b n (v-w)))) :
    μ.map (fun ω => observed X b ω v) ⟂ₘ μ.map (fun ω => observed X b ω w) := by
  let K := shifts (fun n => (b n).toLinearMap) hs P.small.le P.large.le
  obtain ⟨D,hD,hE⟩ := recovery P hj hx hi hm hs hS b
  let A := D ⁻¹' {Kᗮ.orthogonalProjection w}
  have ha : MeasurableSet A := hD (measurableSet_singleton _)
  have he : Kᗮ.orthogonalProjection v ≠ Kᗮ.orthogonalProjection w := by
    rw [Ne,← sub_eq_zero,← map_sub,Submodule.orthogonalProjection_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
    exact hd
  have hf (x : E) : Measurable (fun ω => observed X b ω x) :=
    measurable_pi_lambda _ fun i => (hx i).add measurable_const
  refine ⟨A,ha,?_,?_⟩
  · rw [Measure.map_apply (hf v) ha]
    apply measure_mono_null _ (ae_iff.mp hE)
    intro ω h hω
    exact he ((hω v).symm.trans h)
  · rw [Measure.map_apply (hf w) ha.compl]
    apply measure_mono_null _ (ae_iff.mp hE)
    intro ω h hω
    exact h (hω w)

assert_kernel_only scalar
assert_kernel_only recovery
assert_kernel_only singular
end TetraStereo.Engine.RingSaddle.Directions
