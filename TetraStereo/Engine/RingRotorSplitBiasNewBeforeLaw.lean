import TetraStereo.Engine.RingRotorSplitBiasNewBefore

/-! # Change of drift for every deterministic past restricted to a later minimum -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

variable {E : Set BrownianPath} {F : Set (ℝ × ℝ)}

theorem Process.before_law (P : Process μ ℱ B) (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y)
    (hE : MeasurableSet[BrownianPath.observed a] E) (hF : MeasurableSet F) :
    P.law y (beforeMin a E F) =
      ((P.law x).withDensity (lowDensity x y)) (beforeMin a E F) := by
  let D := fun ω => splitDensity a x y (splitTest a E ω)
  have hm := P.splitTest_meas ha hE
  have ht := onSplit_meas a hF
  rw [measure_congr (P.before_ae ha hy E F),← Measure.map_apply hm ht,
    P.split_density ha hE hx hy,← density_map _ hm (splitDensity_meas a x y),
    Measure.map_apply hm ht]
  change ((P.law x).withDensity D) (splitTest a E ⁻¹' onSplit a F) = _
  have h₁ := (withDensity_absolutelyContinuous (P.law x) D).ae_le
  rw [← measure_congr (h₁ (P.before_ae ha hx E F)),withDensity_apply' D,
    withDensity_apply' (lowDensity x y)]
  exact (lintegral_congr_ae (P.before_eq ha hx hE hF y)).symm

def pairRestrict (p : PairObs) := (pairOffset p,p.2)

theorem pairRestrict_meas : Measurable pairRestrict :=
  pairOffset_meas.prodMk measurable_snd

theorem Process.minRead_density (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    (P.law y).map minRead =
      ((P.law x).map minRead).withDensity (readDensity x y) := by
  have he (z : ℝ) (hz : 0 < z) :
      (P.law z).map minRead = (P.pairLaw z).map pairRestrict := by
    rw [← P.seenPair_law hz,Measure.map_map pairRestrict_meas P.seenPair_meas]
    rfl
  rw [he y hy,he x hx,P.pair_density hx hy,← density_map _ pairRestrict_meas
    (readDensity_meas ..)]
  rfl

theorem Process.minRead_only (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y)
    (hF : MeasurableSet F) :
    P.law y (minRead ⁻¹' F) =
      ((P.law x).withDensity (lowDensity x y)) (minRead ⁻¹' F) := by
  rw [← Measure.map_apply P.minRead_meas hF,← Measure.map_apply P.minRead_meas hF,
    P.minRead_density hx hy,← density_map _ P.minRead_meas (readDensity_meas ..)]
  rfl

theorem Process.lowDensity_prob (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    IsProbabilityMeasure ((P.law x).withDensity (lowDensity x y)) := by
  constructor
  simpa using (P.minRead_only hx hy (F := univ) MeasurableSet.univ).symm

assert_kernel_only Process.before_law
assert_kernel_only Process.minRead_density
end TetraStereo.Engine.RingSaddle.Wiener
