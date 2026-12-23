import TetraStereo.Engine.RingRotorSplitBiasNewPEnvelope

/-! # A strictly positive common Gaussian direction in the infinite experiment -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Vary
open Spectral
open Inverse (Pair infoAt info_pos)
open Launch (Bath stream)
variable (S : ℕ → Pair) (i : ℕ)

open Launch (join w)
open Inverse (window converges)

def influence (t : ℝ) : ℝ :=
  w (S i).v (noise t) (S i).u (infoAt S (i+1) (noise t)) / √(infoAt S i (noise t))

theorem influence_pos (t : ℝ) : 0 < influence S i t := by
  have h := noise_pos t
  have hu := (S i).hu
  have hv := (S i).hv
  have hs := info_pos S i _ h
  have ht := info_pos S (i+1) _ h
  unfold influence w Launch.k
  positivity

theorem influence_cont : Continuous (influence S i) := by
  have hn := noise_cont
  have hf (k : ℕ) : Continuous (fun t => infoAt S k (noise t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Inverse.analytic_info S k _ (noise_pos t)).continuousAt.comp hn.continuousAt
  have hl (t : ℝ) : 1+noise t+noise t*infoAt S (i+1) (noise t) ≠ 0 := by
    have hp := noise_pos t
    have ht := info_pos S (i+1) _ hp
    positivity
  have hh (t : ℝ) : √(infoAt S i (noise t)) ≠ 0 :=
    (sqrt_pos.mpr (info_pos S i _ (noise_pos t))).ne'
  unfold influence w Launch.k
  fun_prop (disch := first | exact hl | exact hh)

theorem approx_limit (t : ℝ) : ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
    ∀ᵐ ω ∂stream, Tendsto
      (fun n => raw S (noise t) i (r n+1) ω / √(infoAt S i (noise t)))
      atTop (𝓝 (fullPath S i ω t)) := by
  have h := (mean_square S (noise_pos t) i).comp (tendsto_add_atTop_nat 1)
  obtain ⟨r,hr,he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine ⟨r,hr.tendsto_atTop,?_⟩
  filter_upwards [he,fullPath_eval S i t,
    ae_all_iff.mpr (fun n => (raw_lp S (noise_pos t) i n).coeFn_toLp)] with ω ht hw hg
  rw [hw,entire]
  refine Tendsto.div_const ?_ _
  exact ht.congr fun n => hg (r n+1)

theorem coefficient_limit (t : ℝ) :
    Tendsto (fun n => w (S i).v (noise t) (S i).u (window S (i+1) n (noise t)) /
      √(infoAt S i (noise t))) atTop (𝓝 (influence S i t)) := by
  have hp := noise_pos t
  have ht := info_pos S (i+1) _ hp
  have hq : 1+noise t+noise t*infoAt S (i+1) (noise t) ≠ 0 := by positivity
  have hv := converges S (i+1) hp
  exact (Tendsto.const_mul _ (((hv.const_mul _).const_add _).div
    ((hv.const_mul _).const_add _) hq)).div_const _

assert_kernel_only influence_pos
assert_kernel_only influence_cont
assert_kernel_only approx_limit
assert_kernel_only coefficient_limit
end TetraStereo.Engine.RingSaddle.Vary
