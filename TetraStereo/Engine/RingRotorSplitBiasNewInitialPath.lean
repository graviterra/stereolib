import TetraStereo.Engine.RingRotorSplitBiasNewRecover

/-! # Exact likelihood for the entire Brownian path observed through its first ultimate minimum -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

/-- The actual initial path. The minimum time is not an extra observable here. -/
def pastAtMinimum (ω : BrownianPath) : BrownianPath where
  value t := ω.value (min t (minimumTime ω))
  con := ω.con.comp (continuous_id.min continuous_const)
  start := by rw [min_eq_left (minimum_nonnegative _),ω.start]

def Process.minimumPathLaw (P : Process μ ℱ B) (x : ℝ) :=
  (P.law x).map pastAtMinimum

def minimumPathWeight (x y : ℝ) (ω : BrownianPath) :=
  changeTerm x y (readDepth ω) (readFirst ω)

theorem minimumPathWeight_meas (x y : ℝ) : Measurable (minimumPathWeight x y) :=
  measurable_const.mul ((measurable_const.mul readDepth_meas).add
    (measurable_const.mul readFirst_meas)).neg.exp

theorem Process.minimum_path_eq (P : Process μ ℱ B) (hx : 0 < x) :
    pastAtMinimum =ᵐ[P.law x] keptPath := by
  filter_upwards [P.seenFirst_eq hx] with ω hw
  unfold pastAtMinimum keptPath
  simp only [hw,max_eq_right (minimum_nonnegative _)]

theorem Process.minimumPath_meas (P : Process μ ℱ B) (hx : 0 < x) :
    AEMeasurable pastAtMinimum (P.law x) :=
  P.keptPath_meas.aemeasurable.congr (P.minimum_path_eq hx).symm

theorem Process.minimumPath_density (P : Process μ ℱ B) (hx : 0 < x) (hy : 0 < y) :
    P.minimumPathLaw y =
      (P.minimumPathLaw x).withDensity (fun ω => ENNReal.ofReal (minimumPathWeight x y ω)) := by
  rw [minimumPathLaw,minimumPathLaw,Measure.map_congr (P.minimum_path_eq hx),
    Measure.map_congr (P.minimum_path_eq hy),← density_map _ P.keptPath_meas
      (minimumPathWeight_meas x y).ennreal_ofReal]
  have he : (fun ω => ENNReal.ofReal (minimumPathWeight x y (keptPath ω))) =ᵐ[P.law x]
      lowDensity x y := by
    filter_upwards [P.first_record hx] with ω hw
    change readDensity x y (readStopped (keptPath ω)) = readDensity x y (minRead ω)
    rw [hw.recover]
  rw [withDensity_congr_ae he]
  ext A hA
  rw [Measure.map_apply P.keptPath_meas hA,Measure.map_apply P.keptPath_meas hA]
  simpa only [preimage_univ,inter_univ] using P.kept_rectangle hx hy hA
    (F := univ) MeasurableSet.univ

theorem Process.minimumPath_read (P : Process μ ℱ B) (hx : 0 < x) :
    (P.minimumPathLaw x).map readStopped = (P.pairLaw x).map pairRestrict := by
  rw [minimumPathLaw,Measure.map_congr (P.minimum_path_eq hx),
    Measure.map_map readStopped_meas P.keptPath_meas,← P.seenPair_law hx,
    Measure.map_map pairRestrict_meas P.seenPair_meas]
  apply Measure.map_congr
  filter_upwards [P.first_record hx] with ω hw
  exact hw.recover

assert_kernel_only Process.minimumPath_density
assert_kernel_only Process.minimumPath_read
end TetraStereo.Engine.RingSaddle.Wiener
