import TetraStereo.Engine.RingRotorSplitBiasNewStoppedTest

/-! # Reading the depth and first attainment time from the stopped path alone -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

def readDepth (ω : BrownianPath) :=
  limsup (fun n : ℕ => dropThrough n ω) atTop

def probeTime (n : ℕ) (q : ℚ) (ω : BrownianPath) :=
  if dropThrough (max 0 (q : ℝ)) ω = readDepth ω then max 0 (q : ℝ) else (n:ℝ)

def readFirst (ω : BrownianPath) :=
  limsup (fun n : ℕ => ⨅ q : ℚ, probeTime n q ω) atTop

def readStopped (ω : BrownianPath) := (readDepth ω,readFirst ω)

theorem drop_all (ha : 0 ≤ a) : Measurable (dropThrough a) :=
  (drop_meas ha).mono (BrownianPath.observed.le _) le_rfl

theorem readDepth_meas : Measurable readDepth :=
  Measurable.limsup (f := fun n : ℕ => dropThrough n)
    fun n => drop_all (Nat.cast_nonneg n)

theorem probeTime_meas (n : ℕ) (q : ℚ) : Measurable (probeTime n q) :=
  Measurable.ite (measurableSet_eq_fun (drop_all (le_max_left _ _))
    readDepth_meas) measurable_const measurable_const

theorem readFirst_meas : Measurable readFirst :=
  Measurable.limsup (f := fun n ω => ⨅ q : ℚ, probeTime n q ω)
    fun n => Measurable.iInf fun q => probeTime_meas n q

theorem readStopped_meas : Measurable readStopped :=
  readDepth_meas.prodMk readFirst_meas

variable {ω : BrownianPath}

theorem FirstLow.test (h : FirstLow ω) (ha : 0 ≤ a) :
    dropThrough a (keptPath ω) = observedOffset ω ↔ seenFirst ω ≤ a := by
  obtain ⟨u,hu,he⟩ := drop_attained (keptPath ω) ha
  change ω.value (min u (max 0 (seenFirst ω))) = _ at he
  rw [max_eq_right h.nonneg] at he
  have hn := le_min hu.1 h.nonneg
  constructor
  · intro ht
    rw [ht] at he
    exact (h.first _ hn he).trans ((min_le_left _ _).trans hu.2)
  intro ht
  have hl := drop_le (keptPath ω) (show seenFirst ω ∈ Icc 0 a from ⟨h.nonneg,ht⟩)
  change _ ≤ ω.value (min (seenFirst ω) (max 0 (seenFirst ω))) at hl
  rw [min_eq_left (le_max_right _ _),h.hit] at hl
  linarith [h.bound _ hn]

theorem FirstLow.read_depth (h : FirstLow ω) :
    readDepth (keptPath ω) = observedOffset ω := by
  apply Tendsto.limsup_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (seenFirst ω))]
    with n hn using ((h.test (Nat.cast_nonneg n)).mpr hn).symm

theorem FirstLow.read_first (h : FirstLow ω) :
    readFirst (keptPath ω) = seenFirst ω := by
  apply Tendsto.limsup_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (seenFirst ω))]
    with n hn
  have hb (q : ℚ) : seenFirst ω ≤ probeTime n q (keptPath ω) := by
    rw [probeTime,h.read_depth]
    split
    · exact (h.test (le_max_left _ _)).mp ‹_›
    exact hn
  have hc : BddBelow (range (fun q => probeTime n q (keptPath ω))) :=
    ⟨seenFirst ω,by rintro _ ⟨q,rfl⟩; exact hb q⟩
  refine le_antisymm (le_ciInf hb) ?_
  by_contra! hl
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
  have hm := max_eq_right (h.nonneg.trans hq.le)
  have hi := ciInf_le hc q
  rw [probeTime,h.read_depth,hm,if_pos ((h.test (h.nonneg.trans hq.le)).mpr hq.le)] at hi
  exact hq'.not_ge hi

theorem FirstLow.recover (h : FirstLow ω) :
    readStopped (keptPath ω) = minRead ω :=
  Prod.ext h.read_depth h.read_first

assert_kernel_only FirstLow.recover
end TetraStereo.Engine.RingSaddle.Wiener
