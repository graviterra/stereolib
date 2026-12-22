import TetraStereo.Engine.RingRotorSplitBiasNewProjection

/-! # Fisher information of the entire limiting curve as the second score moment -/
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

variable {b : ℝ}

theorem Process.path_score_ae (P : Process μ ℱ B) (hx : 0 < x) (hb : 0 < b) :
    (fun ω => deriv (fun u => log (minimumPathWeight b u (pastAtMinimum ω))) x) =ᵐ[P.law x]
      completeScore x := by
  filter_upwards [P.first_record hx,P.minimum_path_eq hx,P.seenFirst_eq hx] with ω hw he ht
  rw [(minimumPath_derivative hb hx _).deriv,he,hw.read_depth,hw.read_first,ht]
  rfl

theorem Process.path_curve_projection (P : Process μ ℱ B) (hx : 0 < x) (hb : 0 < b) :
    (fun ω => deriv (curveLog b ω) x) =ᵐ[P.law x]
      (P.law x)[fun ω => deriv (fun u => log (minimumPathWeight b u (pastAtMinimum ω))) x |
        entireCurve] :=
  (P.curve_projection hx b).trans (condExp_congr_ae (P.path_score_ae hx hb).symm)

theorem Process.curveScore_L2 (P : Process μ ℱ B) (hx : 0 < x) (b : ℝ) :
    MemLp (fun ω => deriv (curveLog b ω) x) 2 (P.law x) :=
  (P.completeScore_mem hx).condExp.ae_eq (P.curve_projection hx b).symm

theorem Process.curve_centered (P : Process μ ℱ B) (hx : 0 < x) (b : ℝ) :
    (∫ ω, deriv (curveLog b ω) x ∂P.law x) = 0 := by
  rw [integral_congr_ae (P.curve_projection hx b),integral_condExp P.whole_sub,
    P.completeScore_centered hx]

theorem Process.curve_fisher (P : Process μ ℱ B) (hx : 0 < x) (b : ℝ) :
    (∫ ω, (deriv (curveLog b ω) x)^2 ∂P.law x) =
      ((∑' n : ℕ, (1:ℝ)/((n:ℝ)+1)^3) + 1/6)/x^2 := by
  have h := integral_condVar_add_variance_condExp P.whole_sub (P.completeScore_mem hx)
  rw [variance_eq_sub (P.completeScore_mem hx).condExp,
    variance_eq_sub (P.completeScore_mem hx),integral_condExp P.whole_sub,
    P.completeScore_centered hx,integral_congr_ae (P.variance_loss hx),integral_const_mul,
    P.average_variance hx] at h
  have h₁ := P.completeScore_info hx
  have h₂ : (fun ω => (deriv (curveLog b ω) x)^2) =ᵐ[P.law x]
      ((P.law x)[completeScore x | entireCurve])^2 :=
    (P.curve_projection hx b).mono fun _ he => congrArg (fun z => z^2) he
  rw [integral_congr_ae h₂]
  change x^2 * _ + ((∫ ω, (((P.law x)[completeScore x | entireCurve])^2) ω ∂P.law x) - _) =
    (∫ ω, completeScore x ω ^2 ∂P.law x) - _ at h
  rw [h₁] at h
  field_simp at h ⊢
  linarith

assert_kernel_only Process.path_curve_projection
assert_kernel_only Process.curveScore_L2
assert_kernel_only Process.curve_centered
assert_kernel_only Process.curve_fisher
end TetraStereo.Engine.RingSaddle.Wiener
