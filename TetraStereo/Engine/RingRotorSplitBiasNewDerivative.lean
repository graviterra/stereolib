import TetraStereo.Engine.RingRotorSplitBiasNewRoot
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! # A measurable derivative candidate on the observed curve space itself -/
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


abbrev CurveReadout := Ioi (0:ℝ) → ℝ

def Process.rootReading (P : Process μ ℱ B) (b x : ℝ) (v : CurveReadout) :=
  √(((P.curveLaw x).rnDeriv (P.curveLaw b) v).toReal)

omit [IsProbabilityMeasure μ] in
theorem Process.rootReading_meas (P : Process μ ℱ B) (b x : ℝ) :
    Measurable (P.rootReading b x) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt

theorem Process.rootReading_mem (P : Process μ ℱ B) (b x : ℝ) :
    MemLp (P.rootReading b x) 2 (P.curveLaw b) := by
  apply (memLp_two_iff_integrable_sq (P.rootReading_meas b x).aestronglyMeasurable).mpr
  simp only [rootReading,sq_sqrt ENNReal.toReal_nonneg]
  exact Measure.integrable_toReal_rnDeriv

theorem Process.rootReading_ae (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law b, P.rootReading b x (rangeCurve ω) = curveRoot b ω x := by
  filter_upwards [P.curveLog_likelihood hb hx] with ω he
  rw [rootReading,← he,curveRoot,← sqrt_sq (exp_pos (curveLog b ω x/2)).le,
    sq,← exp_add,add_halves]

def Process.rootDerivative (P : Process μ ℱ B) (b x : ℝ) (v : CurveReadout) :=
  limsup (fun n : ℕ => (P.rootReading b (x+1/((n:ℝ)+1)) v -
    P.rootReading b x v)/(1/((n:ℝ)+1))) atTop

omit [IsProbabilityMeasure μ] in
theorem Process.rootDerivative_meas (P : Process μ ℱ B) (b x : ℝ) :
    Measurable (P.rootDerivative b x) :=
  Measurable.limsup (f := fun n : ℕ => fun v => (P.rootReading b (x+1/((n:ℝ)+1)) v -
    P.rootReading b x v)/(1/((n:ℝ)+1))) fun _ =>
      ((P.rootReading_meas b _).sub (P.rootReading_meas b _)).div_const _

theorem Process.rootDerivative_ae (P : Process μ ℱ B) (hb : 0 < b) (hx : 0 < x) :
    ∀ᵐ ω ∂P.law b, P.rootDerivative b x (rangeCurve ω) = rootSlope b ω x := by
  let z := fun n : ℕ => x+1/((n:ℝ)+1)
  have ht : Tendsto z atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa [z] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add x
    · exact ne_of_gt (lt_add_of_pos_right _ (by positivity))
  filter_upwards [P.full_square hb,P.rootReading_ae hb hx,
    ae_all_iff.mpr (fun n => P.rootReading_ae hb (show 0 < z n by unfold z; positivity))]
    with ω hs h₀ he
  apply Tendsto.limsup_eq
  have hh := (root_prime hs b hx).tendsto_slope
  rw [slope_fun_def_field] at hh
  refine (hh.comp ht).congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [he n,h₀,show z n-x = 1/((n:ℝ)+1) by unfold z; ring]

assert_kernel_only Process.rootReading_mem
assert_kernel_only Process.rootDerivative_ae
end TetraStereo.Engine.RingSaddle.Wiener
