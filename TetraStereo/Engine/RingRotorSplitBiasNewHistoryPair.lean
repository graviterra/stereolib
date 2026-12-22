import TetraStereo.Engine.RingRotorSplitBiasNewSplitLow

/-! # Likelihood for a fixed past test and the future curve and minimum time -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

abbrev PastTest := ℝ × ℝ × ℝ
abbrev SplitTest := PastTest × PairObs

def pastTest (a : ℝ) (E : Set BrownianPath) (ω : BrownianPath) : PastTest :=
  (E.indicator (fun _ => 1) ω,atTime a ω,dropThrough a ω)

def splitTest (a : ℝ) (E : Set BrownianPath) (ω : BrownianPath) : SplitTest :=
  (pastTest a E ω,seenPair (afterPath a ω))

def pastDensity (a x y : ℝ) (p : PastTest) : ℝ≥0∞ :=
  ENNReal.ofReal (exp ((y-x)*p.2.1 - a*(y^2-x^2)/2))

def splitDensity (a x y : ℝ) (p : SplitTest) : ℝ≥0∞ :=
  pastDensity a x y p.1 * ENNReal.ofReal (pairWeight x y p.2)

variable {E : Set BrownianPath}

theorem pastTest_meas (ha : 0 ≤ a) (hE : MeasurableSet[BrownianPath.observed a] E) :
    Measurable[BrownianPath.observed a] (pastTest a E) :=
  (measurable_const.indicator hE).prodMk ((visible _ ha).prodMk (drop_meas ha))

theorem Process.splitTest_meas (P : Process μ ℱ B) (ha : 0 ≤ a)
    (hE : MeasurableSet[BrownianPath.observed a] E) :
    Measurable (splitTest a E) :=
  ((pastTest_meas ha hE).mono (BrownianPath.observed.le _) le_rfl).prodMk
    (P.seenPair_meas.comp (afterPath_meas ha))

theorem pastDensity_meas (a x y : ℝ) : Measurable (pastDensity a x y) := by
  unfold pastDensity
  fun_prop

theorem splitDensity_meas (a x y : ℝ) : Measurable (splitDensity a x y) :=
  ((pastDensity_meas a x y).comp measurable_fst).mul
    ((pairWeight_meas x y).ennreal_ofReal.comp measurable_snd)

theorem Process.past_density (P : Process μ ℱ B) (ha : 0 ≤ a)
    (hE : MeasurableSet[BrownianPath.observed a] E) (x y : ℝ) :
    (P.law y).map (pastTest a E) =
      ((P.law x).map (pastTest a E)).withDensity (pastDensity a x y) := by
  have hm := pastTest_meas ha hE
  have hm' := hm.mono (BrownianPath.observed.le _) le_rfl
  let D := fun k (p : PastTest) => density k a p.2.1
  have hd (k) : Measurable (D k) := (measurable_density k a).comp
    (measurable_fst.comp measurable_snd)
  have he (k) : (P.law k).map (pastTest a E) =
      ((P.law 0).map (pastTest a E)).withDensity (D k) := by
    rw [← density_map _ hm' (hd k)]
    ext V hV
    rw [Measure.map_apply hm' hV,Measure.map_apply hm' hV,P.gaussian_time ha (hm hV)]
    rfl
  rw [he y,he x,← withDensity_mul _ (hd x) (pastDensity_meas ..)]
  apply congrArg (Measure.withDensity _)
  funext p
  rw [Pi.mul_apply]
  unfold D density pastDensity
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  congr 2
  ring

theorem Process.split_density (P : Process μ ℱ B) (ha : 0 ≤ a)
    (hE : MeasurableSet[BrownianPath.observed a] E) (hx : 0 < x) (hy : 0 < y) :
    (P.law y).map (splitTest a E) =
      ((P.law x).map (splitTest a E)).withDensity (splitDensity a x y) := by
  letI := P.pair_prob hx
  unfold splitTest
  rw [P.pair_indep ha hx (pastTest_meas ha hE),P.pair_indep ha hy (pastTest_meas ha hE),
    P.past_density ha hE x y,P.pair_density hx hy,prod_withDensity (pastDensity_meas ..)
      (pairWeight_meas x y).ennreal_ofReal]
  rfl

assert_kernel_only Process.split_density
end TetraStereo.Engine.RingSaddle.Wiener
