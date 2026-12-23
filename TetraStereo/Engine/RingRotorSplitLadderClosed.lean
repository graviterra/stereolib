import TetraStereo.Engine.RingRotorSplitLadderMeanSquare
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Limits of Gaussian score projections on the original stream -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair record record_regular)
open Launch (Bath bath join normal β k z w first second sensitivity gaussian_combine pair_law
  join_meas rest rest_meas)
open Spectral

open Inverse (segment window window_regular window_mono segment_record infoAt)
open Launch (stream fresh)
open Filter Topology
variable {x : ℝ} (S : ℕ → Pair)

theorem closed_normal {X : ℕ → Lp ℝ 2 stream} {Y : Lp ℝ 2 stream} {v : ℕ → ℝ} {w : ℝ}
    (h : Tendsto X atTop (𝓝 Y)) (hv : Tendsto v atTop (𝓝 w))
    (hl : ∀ n, stream.map (X n) = gaussianReal 0 (v n).toNNReal) :
    stream.map Y = gaussianReal 0 w.toNNReal := by
  obtain ⟨r,hr,he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  apply Measure.ext_of_charFun
  funext t
  let f := fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have ht : Tendsto (fun n => charFun (stream.map (X (r n))) t) atTop
      (𝓝 (charFun (stream.map Y) t)) := by
    simp only [charFun_apply_real]
    change Tendsto (fun n => ∫ x, f x ∂stream.map (X (r n))) atTop
      (𝓝 (∫ x, f x ∂stream.map Y))
    simp only [integral_map (Lp.aestronglyMeasurable _).aemeasurable hf.aestronglyMeasurable]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (hf.measurable.comp (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun y => by
        unfold f
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [he] with y hy
      exact hf.continuousAt.tendsto.comp hy
  simp_rw [hl] at ht
  have hc : Continuous (fun x : ℝ => charFun (gaussianReal 0 x.toNNReal) t) := by
    simp_rw [charFun_gaussianReal]
    fun_prop
  exact tendsto_nhds_unique ht (hc.continuousAt.tendsto.comp (hv.comp hr.tendsto_atTop))

theorem full_normal (hx : 0 < x) (i : ℕ) :
    stream.map (fullVector S hx i) = gaussianReal 0 (infoAt S i x).toNNReal := by
  apply closed_normal (mean_square S hx i) (Inverse.converges S i hx)
  intro n
  exact (Measure.map_congr (raw_lp S hx i n).coeFn_toLp).trans (raw_law S hx i n)

theorem linear_eval {ι : Type*} (I : Finset ι) (c : ι → ℝ)
    (Y : ι → Lp ℝ 2 stream) :
    ∀ᵐ ω ∂stream, (∑ i ∈ I, c i • Y i : Lp ℝ 2 stream) ω = ∑ i ∈ I, c i * Y i ω := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ..
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [ih,Lp.coeFn_add (c i • Y i) (∑ j ∈ I, c j • Y j),
      Lp.coeFn_smul (c i) (Y i)] with ω h₁ h₂ h₃
    rw [h₂,Pi.add_apply,h₃,Pi.smul_apply,smul_eq_mul,h₁,Finset.sum_insert hi]

assert_kernel_only full_normal
assert_kernel_only linear_eval
end TetraStereo.Engine.RingSaddle.Vary
