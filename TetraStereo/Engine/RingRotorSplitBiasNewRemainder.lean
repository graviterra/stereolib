import TetraStereo.Engine.RingRotorSplitBiasNewMajor

/-! # Uniform local domination of squared remainders -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

variable {b : ℝ} {ω : BrownianPath}


def Process.squaredRemainder (P : Process μ ℱ B) (b x y : ℝ) (v : CurveReadout) :=
  ((P.rootReading b y v - P.rootReading b x v)/(y-x) - P.rootDerivative b x v)^2

def pathRemainder (b x y : ℝ) (ω : BrownianPath) :=
  ((curveRoot b ω y - curveRoot b ω x)/(y-x) - rootSlope b ω x)^2

omit [IsProbabilityMeasure μ] in
theorem Process.squaredRemainder_meas (P : Process μ ℱ B) (b x y : ℝ) :
    Measurable (P.squaredRemainder b x y) :=
  ((((P.rootReading_meas b y).sub (P.rootReading_meas b x)).div_const _).sub
    (P.rootDerivative_meas b x)).pow_const _

theorem Process.pathRemainder_ae (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    (P.squaredRemainder b x y ∘ rangeCurve) =ᵐ[P.law b] pathRemainder b x y := by
  filter_upwards [P.rootReading_ae hb hx,P.rootReading_ae hb hy,P.rootDerivative_ae hb hx]
    with ω hh ht he
  rw [Function.comp_apply,squaredRemainder,pathRemainder,hh,ht,he]

theorem pathRemainder_le (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (ho : 0 ≤ shortfall ω) (hb : 0 < b) (hx : x ∈ Icc b a) (hy : y ∈ Icc b a)
    (hne : y ≠ x) :
    ‖pathRemainder b x y ω‖ ≤ (2*envelope b a ω)^2 := by
  rw [pathRemainder,norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (root_quotient_le hs ho hb hx hy hne)
    (rootSlope_le hs ho hb hx))

theorem pathRemainder_zero (hs : Summable (fun r : switches ω => (r:ℝ)^2))
    (b : ℝ) (hx : 0 < x) :
    Tendsto (fun y => pathRemainder b x y ω) (𝓝[≠] x) (𝓝 0) := by
  have hh := (root_prime hs b hx).tendsto_slope
  rw [slope_fun_def_field] at hh
  simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using
    (hh.sub_const (rootSlope b ω x)).pow 2

assert_kernel_only pathRemainder_le
assert_kernel_only pathRemainder_zero

/-- Differentiability in quadratic mean at every drift larger than the reference.
The remainder is integrated on the observed curve space. -/
theorem Process.curve_dqm (P : Process μ ℱ B) (hb : 0 < b) (hx : b < x) :
    Tendsto (fun y => ∫ v, P.squaredRemainder b x y v ∂P.curveLaw b) (𝓝[≠] x) (𝓝 0) := by
  let a := x+1
  have hp := hb.trans hx
  have hh : ∀ᶠ y in 𝓝[≠] x, y ∈ Icc b a :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx (lt_add_one x))
  have hm := rangeCurve_meas.mono P.whole_sub le_rfl
  have hd : Tendsto (fun y => ∫ ω, pathRemainder b x y ω ∂P.law b)
      (𝓝[≠] x) (𝓝 (∫ _ : BrownianPath, (0:ℝ) ∂P.law b)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => (2*envelope b a ω)^2) ?_ ?_ ((P.envelope_mem hb a).const_mul 2).integrable_sq ?_
    · filter_upwards [hh] with y hy
      exact ((P.squaredRemainder_meas b x y).comp hm).aestronglyMeasurable.congr
        (P.pathRemainder_ae hb hp (hb.trans_le hy.1))
    · filter_upwards [hh,self_mem_nhdsWithin] with y hy hne
      filter_upwards [P.full_square hb,P.shortfall_nonneg hb] with ω hs ho
      exact pathRemainder_le hs ho hb ⟨hx.le,(lt_add_one x).le⟩ hy hne
    · filter_upwards [P.full_square hb] with ω hs
      exact pathRemainder_zero hs b hp
  rw [integral_zero] at hd
  refine hd.congr' ?_
  filter_upwards [hh] with y hy
  rw [curveLaw,integral_map hm.aemeasurable
    (P.squaredRemainder_meas b x y).aestronglyMeasurable]
  exact integral_congr_ae (P.pathRemainder_ae hb hp (hb.trans_le hy.1)).symm

assert_kernel_only Process.curve_dqm
end TetraStereo.Engine.RingSaddle.Wiener
