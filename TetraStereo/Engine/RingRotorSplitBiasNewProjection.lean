import TetraStereo.Engine.RingRotorSplitBiasNewLossVariance

/-! # Projection of the path score and exact conditional variance loss -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {c d a x : ℝ}
open SplitTime

def completeScore (x : ℝ) (ω : BrownianPath) := 1/x - combined x ω

theorem Process.completeScore_mem (P : Process μ ℱ B) (hx : 0 < x) :
    MemLp (completeScore x) 2 (P.law x) := by
  have hd := (memLp_two_iff_integrable_sq (P.combined_meas hx).aestronglyMeasurable).mpr
    (P.combined_square hx).1
  exact (memLp_const _).sub hd

theorem Process.completeScore_centered (P : Process μ ℱ B) (hx : 0 < x) :
    (∫ ω, completeScore x ω ∂P.law x) = 0 := by
  unfold completeScore
  obtain ⟨hi,he⟩ := P.combined_mean hx
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,he,sub_self]

theorem Process.completeScore_info (P : Process μ ℱ B) (hx : 0 < x) :
    (∫ ω, completeScore x ω ^2 ∂P.law x) = 3/(2*x^2) := by
  have h := P.pair_fisher hx hx
  simp_rw [pair_score hx hx] at h
  have hm : Measurable (fun p => (1/x-scoreView x p)^2) :=
    (measurable_const.sub (scoreView_meas x)).pow_const _
  rw [pairLaw,integral_map (P.pair_meas hx) hm.aestronglyMeasurable] at h
  exact h

theorem Process.project_complete (P : Process μ ℱ B) (hx : 0 < x) :
    (P.law x)[completeScore x | entireCurve] =ᵐ[P.law x]
      fun ω => 1/x - (observedOffset ω + x * (P.law x)[minimumTime | entireCurve] ω) := by
  have hm := (P.minimum_mean hx).1
  have hi : Integrable observedOffset (P.law x) := by
    have h := (P.combined_mean hx).1.sub (hm.const_mul x)
    simpa [Pi.sub_def,combined] using h
  have he : completeScore x = (fun _ => 1/x) - (observedOffset + x • minimumTime) := rfl
  have h₁ : Integrable (x • minimumTime) (P.law x) := hm.const_mul x
  rw [he]
  filter_upwards [condExp_sub (integrable_const (1/x)) (hi.add h₁) entireCurve,
    condExp_add hi h₁ entireCurve,condExp_smul (μ := P.law x) x minimumTime entireCurve]
    with ω hw hh hs
  rw [hw,Pi.sub_apply,condExp_const P.whole_sub,hh,Pi.add_apply,hs,
    condExp_of_stronglyMeasurable P.whole_sub offset_seen.stronglyMeasurable hi]
  rfl

theorem Process.curve_projection (P : Process μ ℱ B) (hx : 0 < x) (b : ℝ) :
    (fun ω => deriv (curveLog b ω) x) =ᵐ[P.law x]
      (P.law x)[completeScore x | entireCurve] := by
  filter_upwards [P.project_complete hx,P.minimum_projection hx,P.offset_eq hx,
    P.full_square hx] with ω he hv ho hs
  rw [he,(curveLog_derivative hs b hx).deriv,curveScore,hv,ho]
  ring

theorem Process.variance_loss (P : Process μ ℱ B) (hx : 0 < x) :
    condVar entireCurve (completeScore x) (P.law x) =ᵐ[P.law x]
      fun ω => x^2 * condVar entireCurve minimumTime (P.law x) ω := by
  let ν := P.law x
  let D := minimumTime - ν[minimumTime | entireCurve]
  have he : (completeScore x - ν[completeScore x | entireCurve])^2 =ᵐ[ν] (x^2) • (D^2) := by
    filter_upwards [P.project_complete hx] with ω hw
    simp only [ν,Pi.pow_apply,Pi.sub_apply,hw,Pi.smul_apply,smul_eq_mul,D,completeScore,combined]
    ring
  exact (condExp_congr_ae he).trans (condExp_smul (x^2) (D^2) entireCurve)

assert_kernel_only Process.curve_projection
assert_kernel_only Process.variance_loss
end TetraStereo.Engine.RingSaddle.Wiener
