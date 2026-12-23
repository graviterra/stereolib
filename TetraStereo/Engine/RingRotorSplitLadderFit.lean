import TetraStereo.Engine.RingRotorSplitLadderRegression

/-! # One Borel fit yields the continuous velocity estimate for all launches together -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair infoAt info_pos)
open Launch (Bath stream)
open Spectral
open TetraStereo.Engine.RingSaddle.Profile (energy)
variable (S : ℕ → Pair) (i : ℕ)

open TopologicalSpace
open Launch (Record)
local instance fitMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance fitMeasBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

def fittingPath (d : ℝ) (ω : Bath) : C(ℝ,ℝ) :=
  ⟨fun t => d + fullPath S i ω t / √(infoAt S i (noise t)), by
    have hf : Continuous (fun t => infoAt S i (noise t)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (Inverse.analytic_info S i _ (noise_pos t)).continuousAt.comp noise_cont.continuousAt
    exact continuous_const.add ((fullPath S i ω).continuous.div hf.sqrt
      fun t => (sqrt_pos.mpr (info_pos S i _ (noise_pos t))).ne')⟩

def panelRecord (d : ℝ) (ω : Bath) (n : ℕ) :=
  observed S (noise (denseSeq ℝ n)) i d ω

theorem panelRecord_meas (d : ℝ) : Measurable (panelRecord S i d) :=
  measurable_pi_lambda _ fun _ => observed_meas S i _ _

theorem universal_fit :
    ∃ D : (ℕ → Record) → C(ℝ,ℝ), Measurable D ∧
      ∀ᵐ ω ∂stream, ∀ d, D (panelRecord S i d ω) = fittingPath S i d ω := by
  let samp := fun (f : C(ℝ,ℝ)) n => f (denseSeq ℝ n)
  have he : MeasurableEmbedding samp := by
    have hm : Measurable samp := measurable_pi_lambda _ fun n =>
      (continuous_eval_const (denseSeq ℝ n)).measurable
    apply hm.measurableEmbedding
    intro f g hfg
    apply DFunLike.coe_injective
    apply Continuous.ext_on (denseRange_denseSeq ℝ) f.continuous g.continuous
    rintro _ ⟨n,rfl⟩
    exact congrFun hfg n
  obtain ⟨D,hm,hd⟩ := he.exists_measurable_extend measurable_id (fun _ => inferInstance)
  let r := fun (y : ℕ → Record) n => regression S i (denseSeq ℝ n) (y n)
  have hr : Measurable r := measurable_pi_lambda _ fun n =>
    (regression_meas S i _).comp (measurable_pi_apply n)
  refine ⟨D ∘ r,hm.comp hr,?_⟩
  filter_upwards [ae_all_iff.mpr fun n => regression_eq S i (denseSeq ℝ n)] with ω hw
  intro d
  have hx : r (panelRecord S i d ω) = samp (fittingPath S i d ω) := funext fun n => hw n d
  rw [Function.comp_apply,hx]
  exact congrFun hd _

theorem fitting_zeros (d : ℝ) (ω : Bath) (l r : ℝ) :
    Mesh.roots (fun t => fittingPath S i d ω t - d) l r =
      Mesh.roots (fullPath S i ω) l r := by
  have he (t) : fittingPath S i d ω t - d = 0 ↔ fullPath S i ω t = 0 := by
    have hp := sqrt_pos.mpr (info_pos S i _ (noise_pos t))
    change d + fullPath S i ω t / √(infoAt S i (noise t)) - d = 0 ↔ _
    simp [hp.ne']
  simp only [Mesh.roots,he]

assert_kernel_only universal_fit
assert_kernel_only fitting_zeros
end TetraStereo.Engine.RingSaddle.Vary
