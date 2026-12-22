import TetraStereo.Engine.RingRotorSplitBiasNewFuture

/-! # Measurable observations of the future time and curve -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

def seenFirst (ω : BrownianPath) :=
  limsup (fun n => observedEarly (horizon n) ω) atTop

def seenPair (ω : BrownianPath) : PairObs := (rangeCurve ω,seenFirst ω)

theorem Process.seenFirst_meas (P : Process μ ℱ B) :
    Measurable seenFirst :=
  Measurable.limsup (f := fun n => observedEarly (horizon n))
    fun n => (P.early_history (horizon_pos n)).mono (P.canonical.history_sub _) le_rfl

theorem Process.seenPair_meas (P : Process μ ℱ B) :
    Measurable seenPair :=
  (rangeCurve_meas.mono P.whole_sub le_rfl).prodMk P.seenFirst_meas

theorem Process.seenFirst_eq (P : Process μ ℱ B) (hx : 0 < x) :
    seenFirst =ᵐ[P.law x] minimumTime := by
  filter_upwards [P.minimum_eventual hx] with ω hw
  exact (tendsto_const_nhds.congr' (hw.mono fun _ h => h.symm)).limsup_eq

theorem Process.seenPair_law (P : Process μ ℱ B) (hx : 0 < x) :
    (P.law x).map seenPair = P.pairLaw x := by
  unfold pairLaw
  apply Measure.map_congr
  filter_upwards [P.seenFirst_eq hx] with ω hw
  exact Prod.ext rfl hw

theorem Process.future_law (P : Process μ ℱ B) (ha : 0 ≤ a) (k : ℝ)
    {E : Set BrownianPath} (hE : MeasurableSet[BrownianPath.observed a] E) :
    ((P.law k).restrict E).map (afterPath a) = (P.law k E) • P.law k := by
  have he := BrownianPath.observed.le a E hE
  rw [law, Measure.restrict_map (P.pathAt_meas _) he,
    Measure.map_map (afterPath_meas ha) (P.pathAt_meas _),
    P.future_restrict ha k (P.pathAt_seen _ _ hE),Measure.map_apply (P.pathAt_meas _) he]
  rfl

theorem Process.future_dist (P : Process μ ℱ B) (ha : 0 ≤ a) (k : ℝ) :
    (P.law k).map (afterPath a) = P.law k := by
  simpa using P.future_law ha k (E := univ) MeasurableSet.univ

theorem Process.pair_indep (P : Process μ ℱ B) (ha : 0 ≤ a) (hx : 0 < x)
    {α : Type*} [MeasurableSpace α] {Y : BrownianPath → α} (hy : Measurable[BrownianPath.observed a] Y) :
    (P.law x).map (fun ω => (Y ω, seenPair (afterPath a ω))) =
      ((P.law x).map Y).prod (P.pairLaw x) := by
  have hm := hy.mono (BrownianPath.observed.le _) le_rfl
  have hj : Measurable (fun ω => (Y ω, seenPair (afterPath a ω))) :=
    hm.prodMk (P.seenPair_meas.comp (afterPath_meas ha))
  letI := P.pair_prob hx
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply hj (hU.prod hV),Measure.prod_prod,Measure.map_apply hm hU,
    ← P.seenPair_law hx,Measure.map_apply P.seenPair_meas hV]
  let E := Y ⁻¹' U
  let F := seenPair ⁻¹' V
  have hF : MeasurableSet F := P.seenPair_meas hV
  change P.law x (E ∩ afterPath a ⁻¹' F) = _
  rw [inter_comm,← Measure.restrict_apply ((afterPath_meas ha) hF),
    ← Measure.map_apply (afterPath_meas ha) hF,P.future_law ha x (hy hU),Measure.smul_apply]
  rfl

assert_kernel_only Process.future_dist
assert_kernel_only Process.pair_indep
end TetraStereo.Engine.RingSaddle.Wiener
