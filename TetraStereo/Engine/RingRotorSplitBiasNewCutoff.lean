import TetraStereo.Engine.RingRotorSplitBiasNewDouble
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # An almost-sure finite upper cutoff for all turns under positive drift -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {x c : ℝ}

private theorem bound_deficit {d r u v b : ℝ} (hx : 0 < x) (hb : 0 < b) (hd : 0 ≤ d)
    (hu : 0 < u) (hv : 0 < v)
    (hl : b < 2*x*v / (x*u)) (hh : exp (x*d)*cosh (x*r)*v ≤ u) :
    d < (4/b)/x ∧ r < (4/b)/x := by
  have he : b < 2*v/u := hl.trans_eq (by field_simp)
  have he' := (lt_div_iff₀ hb).mpr
    (show exp (x*d)*cosh (x*r)*b < 2 by
      apply lt_of_mul_lt_mul_right _ hv.le
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right hh hb.le).trans_lt ((lt_div_iff₀' hu).mp he))
  have hp : 1 ≤ exp (x*d) := one_le_exp_iff.mpr (mul_nonneg hx.le hd)
  have hu' := (le_mul_of_one_le_right (exp_pos (x*d)).le (one_le_cosh (x*r))).trans_lt he'
  have hv' := (le_mul_of_one_le_left (cosh_pos (x*r)).le hp).trans_lt he'
  rw [cosh_eq] at hv'
  rw [lt_div_iff₀' hx,lt_div_iff₀' hx]
  constructor
  · linarith [add_one_le_exp (x*d), show 4/b = 2*(2/b) by ring]
  · linarith [add_one_le_exp (x*r),exp_pos (-(x*r)),show 4/b = 2*(2/b) by ring]

theorem Process.deficit_bound (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, ∃ K > 0, ∀ᶠ n in atTop,
      horizon n - location atTime (horizon n) ω < K ∧
        ranges atTime (horizon n) ω 0 < K := by
  have hy : 0 < 2*x := by positivity
  filter_upwards [P.ratio_pos hx hy,P.scaled_limit hx hy,
      ae_all_iff.mpr (fun n => P.drift_square x (horizon_pos n)),
      ae_all_iff.mpr (fun n => P.drift_valid x (horizon_pos n))]
    with ω hρ ht hs hv
  let b := P.ratio x (2*x) ω/2
  have hb : 0 < b := half_pos hρ
  refine ⟨4/b/x,by positivity,?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hρ))] with n hn
  have hc := horizon_pos n
  have hd := (le_abs_self _).trans (P.canonical.value_bound hc.le ω)
  exact bound_deficit hx hb (sub_nonneg.mpr hd) (likelihoodScale_pos hx hc _ _)
    (likelihoodScale_pos hy hc _ _) hn
    (double_control hx hc (hs n) ((hv n).positive 0))

theorem Process.terminal_leg (P : Process μ ℱ B) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law x, ∃ K > 0, (∀ r, Extrema.Switch (track atTime ω) r → r < K) ∧
      (∀ᶠ n in atTop, location atTime (horizon n) ω = topAt atTime (horizon n) ω) := by
  filter_upwards [P.drift_path x,P.deficit_bound hx,
      ae_all_iff.mpr (fun n => P.drift_enumeration x (horizon_pos n)),
      ae_all_iff.mpr (fun n => P.drift_valid x (horizon_pos n))]
    with ω hp hK he hv
  obtain ⟨K,hK,h⟩ := hK
  refine ⟨K,hK,?_,?_⟩
  · intro r hr
    obtain ⟨n,hn,hn'⟩ := (h.and (horizon_limit.eventually (eventually_gt_atTop r))).exists
    have hm : r ∈ range (ranges atTime (horizon n) ω) := by
      rw [he n]
      exact ⟨⟨hr.1.le,hn'⟩,hr⟩
    obtain ⟨i,rfl⟩ := hm
    exact ((hv n).ordered.antitone (Nat.zero_le i)).trans_lt hn.2
  filter_upwards [h,horizon_limit.eventually (eventually_ge_atTop K)] with n hn hnk
  rcases hp.extreme (horizon_pos n).le with hu|hl
  · exact hu
  exfalso
  have hv := hp.low_le (c := horizon n) (t := 0) ⟨le_rfl,hp.hit_nonneg _⟩
  change location atTime (horizon n) ω = _ at hl
  change _ ≤ ω.value 0 at hv
  rw [ω.start] at hv
  linarith [hn.1]

assert_kernel_only Process.deficit_bound
assert_kernel_only Process.terminal_leg
end TetraStereo.Engine.RingSaddle.Wiener
