import TetraStereo.Engine.RingRotorSplitBiasNewPVersion
import TetraStereo.Engine.RingRotorSplitLadderNonneg

/-! # The normalized full-record error and its exact increment variance -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Vary
open Spectral
open Inverse (Pair infoAt info_pos)
open Launch (Bath stream)
variable (S : ℕ → Pair) (i : ℕ)

def entire (t : ℝ) (ω : Bath) := fullVector S (noise_pos t) i ω / √(infoAt S i (noise t))

def fullPath := RegularPath.version (entire S i)

theorem entire_meas (t : ℝ) : Measurable (entire S i t) :=
  (Lp.stronglyMeasurable _).measurable.div_const _

theorem entire_moments (s t : ℝ) :
    Integrable (fun ω => (entire S i t ω - entire S i s ω)^2) stream ∧
    (∫ ω, (entire S i t ω - entire S i s ω)^2 ∂stream) =
      2-2*kernel (infoAt S i) s t / (√(infoAt S i (noise s))*√(infoAt S i (noise t))) := by
  let u : Bool → ℝ := fun b => if b then t else s
  let c : Bool → ℝ := fun b => if b then 1/√(infoAt S i (noise t))
    else -1/√(infoAt S i (noise s))
  have hm := Wiener.moments
    (show Measurable (fun ω => ∑ j, c j * fullVector S (noise_pos (u j)) i ω) from
      Finset.measurable_fun_sum _ fun _ _ =>
        measurable_const.mul (Lp.stronglyMeasurable _).measurable)
    (full_nonneg S u c i) (full_projection S u c i)
  have he (ω : Bath) :
      (∑ j, c j * fullVector S (noise_pos (u j)) i ω) = entire S i t ω - entire S i s ω := by
    simp only [Fintype.sum_bool,u,c,Bool.false_eq_true,↓reduceIte,entire]
    ring
  simp only [he] at hm
  refine ⟨?_,hm.2.2.trans ?_⟩
  · exact (memLp_two_iff_integrable_sq (hm.1.aestronglyMeasurable)).mp hm.1
  have hd (x) : kernel (infoAt S i) x x = infoAt S i (noise x) := by
    rw [kernel,amplitude,div_eq_iff (add_pos (exp_pos _) (exp_pos _)).ne']
    ring
  have hs := info_pos S i _ (noise_pos s)
  have ht := info_pos S i _ (noise_pos t)
  have hc : kernel (infoAt S i) t s = kernel (infoAt S i) s t := by
    unfold kernel
    rw [add_comm,add_comm (amplitude t)]
  simp only [Fintype.sum_bool,u,c,Bool.false_eq_true,↓reduceIte,hd,hc]
  have hss := sqrt_pos.mpr hs
  have htt := sqrt_pos.mpr ht
  field_simp
  linear_combination -(√(infoAt S i (noise s)))^2 * (sq_sqrt ht.le) -
    (√(infoAt S i (noise t)))^2 * (sq_sqrt hs.le)

assert_kernel_only entire_moments
end TetraStereo.Engine.RingSaddle.Vary
