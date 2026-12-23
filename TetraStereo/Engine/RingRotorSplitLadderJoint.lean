import TetraStereo.Engine.RingRotorSplitLadderProjection
import Mathlib.MeasureTheory.Constructions.Projective

/-! # Equality of the shared-score laws on all finite panels and the cylinder space -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair record record_regular)
open Launch (Bath bath join normal β k z w first second sensitivity gaussian_combine pair_law
  join_meas rest rest_meas)
open Spectral

open Launch.FiniteShift (standard)
variable {ι κ : Type} [Fintype ι] [Fintype κ] (E : Experiment κ)
    (xs : List Pair) (hi : ∀ t, E.info t = record xs (noise t))

@[fun_prop] theorem normalized_meas (t : ℝ) : Measurable (normalized xs t) :=
  (linear_meas _ _).div_const _

include hi in
theorem common_panel (s : ι → ℝ) :
    (bath xs.length).map (fun ω i => normalized xs (s i) ω) =
      (standard (κ ⊕ κ)).map (fun y i => E.Z (s i) y) := by
  classical
  have hx := measurable_pi_lambda _ (fun i => normalized_meas xs (s i))
  have hy := measurable_pi_lambda _ (fun i => E.measurable_Z (s i))
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hx,Measure.map_map L.continuous.measurable hy]
  let a := fun i => L (Pi.single i 1)
  have he : (L : (ι → ℝ) → ℝ) = fun x => ∑ i, a i * x i := by
    funext x
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh : Pi.single i (x i) = x i • (Pi.single i 1 : ι → ℝ) := by
      ext j
      by_cases h : j = i <;> simp [Pi.single_apply, h]
    rw [hh,map_smul,smul_eq_mul,mul_comm]
  rw [he]
  exact congrArg (fun μ => charFun μ 1) (common_projection E s a xs hi)

include hi in
theorem common_cylinders :
    (bath xs.length).map (fun ω t => normalized xs t ω) =
      (standard (κ ⊕ κ)).map (fun y t => E.Z t y) := by
  let P := fun I : Finset ℝ => ((standard (κ ⊕ κ)).map
    (fun y t => E.Z t y)).map (I.restrict : (ℝ → ℝ) → (I → ℝ))
  letI : ∀ I, IsFiniteMeasure (P I) := fun _ => by unfold P; infer_instance
  refine IsProjectiveLimit.unique (α := fun _ : ℝ => ℝ) (P := P) ?_ (fun _ => rfl)
  intro I
  have hr : Measurable (I.restrict : (ℝ → ℝ) → (I → ℝ)) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  unfold P
  rw [Measure.map_map hr (measurable_pi_lambda _ fun t => normalized_meas xs t),
    Measure.map_map hr (measurable_pi_lambda _ fun t => E.measurable_Z t)]
  exact common_panel E xs hi (fun i : I => (i:ℝ))

assert_kernel_only common_cylinders
end TetraStereo.Engine.RingSaddle.Vary
