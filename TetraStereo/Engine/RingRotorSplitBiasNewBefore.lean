import TetraStereo.Engine.RingRotorSplitBiasNewHistoryPair

/-! # Events strictly preceding the first global minimum -/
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

def minRead (ω : BrownianPath) := (observedOffset ω,seenFirst ω)
def readDensity (x y : ℝ) (p : ℝ × ℝ) := ENNReal.ofReal (changeTerm x y p.1 p.2)
def lowDensity (x y : ℝ) (ω : BrownianPath) := readDensity x y (minRead ω)

def beforeMin (a : ℝ) (E : Set BrownianPath) (F : Set (ℝ × ℝ)) :=
  {ω | ω ∈ E ∧ a < seenFirst ω ∧ minRead ω ∈ F}

def onSplit (a : ℝ) (F : Set (ℝ × ℝ)) :=
  {p : SplitTest | p.1.1 = 1 ∧ p.1.2.1 + p.1.2.2 < pairOffset p.2 ∧
    (pairOffset p.2 - p.1.2.1,a + p.2.2) ∈ F}

theorem Process.minRead_meas (P : Process μ ℱ B) : Measurable minRead :=
  (offset_seen.mono P.whole_sub le_rfl).prodMk P.seenFirst_meas

theorem readDensity_meas (x y : ℝ) : Measurable (readDensity x y) := by
  unfold readDensity changeTerm
  fun_prop

theorem Process.lowDensity_meas (P : Process μ ℱ B) (x y : ℝ) :
    Measurable (lowDensity x y) :=
  (readDensity_meas x y).comp P.minRead_meas

theorem Process.before_meas (P : Process μ ℱ B)
    (hE : MeasurableSet[BrownianPath.observed a] E) (hF : MeasurableSet F) :
    MeasurableSet (beforeMin a E F) :=
  (BrownianPath.observed.le a _ hE).inter ((measurableSet_lt measurable_const
    P.seenFirst_meas).inter (P.minRead_meas hF))

theorem onSplit_meas (a : ℝ) (hF : MeasurableSet F) : MeasurableSet (onSplit a F) := by
  have ho : Measurable (fun p : SplitTest => pairOffset p.2) :=
    pairOffset_meas.comp measurable_snd
  have hp : Measurable (fun p : SplitTest => (pairOffset p.2 - p.1.2.1,a+p.2.2)) := by
    fun_prop
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
    ((measurableSet_lt (by fun_prop) ho).inter (hp hF))

theorem Process.before_ae (P : Process μ ℱ B) (ha : 0 ≤ a) (hx : 0 < x) (E F) :
    beforeMin a E F =ᵐ[P.law x] splitTest a E ⁻¹' onSplit a F := by
  filter_upwards [P.split_low hx ha] with ω hw
  obtain ⟨hc,hs⟩ := hw.1.split ha hw.2
  change (ω ∈ E ∧ a < seenFirst ω ∧ minRead ω ∈ F) =
    (E.indicator (fun _ => (1:ℝ)) ω = 1 ∧
      atTime a ω + dropThrough a ω < observedOffset (afterPath a ω) ∧
      (observedOffset (afterPath a ω)-atTime a ω,a+seenFirst (afterPath a ω)) ∈ F)
  rw [← hc]
  by_cases he : ω ∈ E
  · by_cases ht : a < seenFirst ω
    · simp [he,minRead,(hs ht).1,(hs ht).2]
    simp [he,ht]
  simp [he]

theorem Process.before_eq (P : Process μ ℱ B) (ha : 0 ≤ a) (hx : 0 < x)
    (hE : MeasurableSet[BrownianPath.observed a] E) (hF : MeasurableSet F) (y : ℝ) :
    lowDensity x y =ᵐ[(P.law x).restrict (beforeMin a E F)]
      (fun ω => splitDensity a x y (splitTest a E ω)) := by
  filter_upwards [ae_restrict_mem (P.before_meas hE hF),ae_restrict_of_ae (P.split_low hx ha)]
    with ω hw hh
  obtain ⟨hs,ht⟩ := (hh.1.split ha hh.2).2 hw.2.1
  change ENNReal.ofReal (changeTerm x y (observedOffset ω) (seenFirst ω)) =
    ENNReal.ofReal (exp ((y-x)*atTime a ω - a*(y^2-x^2)/2)) *
      ENNReal.ofReal (changeTerm x y (observedOffset (afterPath a ω)) (seenFirst (afterPath a ω)))
  rw [hs,ht,← ENNReal.ofReal_mul (exp_pos _).le,changeTerm,changeTerm,
    mul_left_comm (exp _),← exp_add]
  congr 3
  ring

assert_kernel_only Process.before_ae
assert_kernel_only Process.before_eq
end TetraStereo.Engine.RingSaddle.Wiener
