import TetraStereo.Engine.RingRotorSplitStream
import TetraStereo.Engine.RingRotorSplitKineticWhite

/-! # The whole standardized innovation sequence is the independent Gaussian stream -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Kinetic
open Wiener Sampled Missing Missing.OU Launch Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t : ℝ}

theorem white_stream (H : Wiener.Process μ ℱ B) (ht : 0 < t) :
    μ.map (white B t) = Launch.stream := by
  have hm := white_meas H ht
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  unfold Launch.stream
  apply Measure.eq_infinitePi
  intro I A hA
  rw [Measure.map_apply hm (MeasurableSet.pi (Finset.countable_toSet I) (fun i _ => hA i))]
  induction I using Finset.induction_on_max with
  | h0 => simp
  | step j I hj ih =>
    have hj' : j ∉ I := fun h => (hj j h).false
    let X : Ω → I → ℝ × ℝ := fun ω i => white B t ω i
    let U := Set.univ.pi fun i : I => A i
    have hu : MeasurableSet U := MeasurableSet.univ_pi fun i => hA i
    have hx : Measurable[ℱ (j*t)] X := by
      have he (i : I) := white_known H ht (hj i i.property)
      letI := ℱ (j*t)
      exact measurable_pi_lambda _ he
    let Y := fun ω => white B t ω j
    have hi : IndepFun X Y μ :=
      (block_fresh H (by positivity : 0 ≤ (j:ℝ)*t) ht.le hx).comp measurable_id (scale_meas t)
    have hv := hi.measure_inter_preimage_eq_mul U (A j) hu (hA j)
    have hy : μ (Y ⁻¹' A j) = (normal.prod normal) (A j) := by
      have hY : Measurable Y := (measurable_pi_apply j).comp hm
      rw [← Measure.map_apply hY (hA j)]
      exact congrArg (fun ρ : Measure (ℝ × ℝ) => ρ (A j)) (white_law H ht j)
    have he : X ⁻¹' U = white B t ⁻¹' Set.pi (↑I) A := by
      ext ω
      simp [U,X,Set.mem_pi]
    have hf : white B t ⁻¹' Set.pi (↑(insert j I)) A = X ⁻¹' U ∩ Y ⁻¹' A j := by
      rw [he]
      ext ω
      simp [Set.mem_pi,Y,and_comm]
    rw [hf,hv,he,ih,hy,Finset.prod_insert hj',mul_comm]

assert_kernel_only white_stream
end TetraStereo.Engine.RingSaddle.Kinetic
