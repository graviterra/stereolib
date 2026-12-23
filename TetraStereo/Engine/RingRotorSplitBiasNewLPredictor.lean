import TetraStereo.Engine.RingRotorSplitBiasNewLHistory

/-! # Observable predictors and exact variance reductions under the original stream law -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

/-- Convert the latest-first sequence of extending signs into switches. -/
def switches : List Bool → List Bool
  | q :: r :: bs => (q != r) :: switches (r :: bs)
  | _ => []

theorem switches_decode (q : Bool) (bs : List Bool) : switches (decode q bs) = bs := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih =>
    rw [decode]
    have he (r : Bool) : switches (q :: decode r bs) = (q != r) :: switches (decode r bs) := by
      cases bs <;> rfl
    rw [he,ih]
    cases q <;> cases b <;> rfl

def predictEarlier (j : ℕ) (bs : List Bool) := past j (switches bs)
def predictCompletion (j : ℕ) (bs : List Bool) := predictEarlier j bs + unitTime j
def predictMaximum (j : ℕ) (bs : List Bool) :=
  predictEarlier j bs + unitTime j * (if bs.headD false then 1 else 0)

theorem possible {j : ℕ} (hj : 1 ≤ j) (w : Bits) :
    predictEarlier j (signs j w) = forecast j (observed j w).1 ∧
    predictCompletion j (signs j w) = forecast j (observed j w).1 + unitTime j ∧
    predictMaximum j (signs j w) = predictHigh j (observed j w) := by
  have hd (q : Bool) (bs : List Bool) : (decode q bs).headD false = q := by
    cases bs <;> rfl
  simp only [predictMaximum,predictCompletion,predictEarlier,signs_eq hj,switches_decode,
    hd,forecast,predictHigh,changed, and_self]

theorem stream_means {j : ℕ} (hj : 1 ≤ j) (ψ : List Bool → ℝ) :
    Mean stream (fun w => ψ (signs j w) *
      (finish (observed j w).1 - predictCompletion j (signs j w))) 0 ∧
    Mean stream (fun w => ψ (signs j w) *
      (earlier (observed j w).1 - predictEarlier j (signs j w))) 0 ∧
    Mean stream (fun w => ψ (signs j w) *
      ((highTime (observed j w):ℝ) - predictMaximum j (signs j w))) 0 := by
  simpa only [latestError,pastError,high_time,sub_add_eq_sub_sub,
    fun w => (possible hj w).1, fun w => (possible hj w).2.1,
    fun w => (possible hj w).2.2] using signed_projection hj ψ

theorem spread_pull {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    {T : Bits → X} {μ : Measure X} (h : MeasurePreserving T stream μ) (f : X → ℝ) :
    spread stream (fun w => f (T w)) = spread μ f := by
  rw [spread,spread,← h.map_eq,integral_map h.measurable.aemeasurable
    (measurable_of_countable (fun x => f x ^ 2)).aestronglyMeasurable,
    integral_map h.measurable.aemeasurable (measurable_of_countable f).aestronglyMeasurable]

theorem stream_gains {j : ℕ} (hj : 2 ≤ j) :
    spread stream (fun w => predictCompletion j (signs j w)) /
      spread stream (fun w => finish (observed j w).1) = (3*(j:ℝ)-2)/(9*(j+2)) ∧
    spread stream (fun w => predictEarlier j (signs j w)) /
      spread stream (fun w => earlier (observed j w).1) =
      5*((j:ℝ)+1)*(3*j-2)/(3*(j+2)*(7*j-9)) ∧
    spread stream (fun w => predictMaximum j (signs j w)) /
      spread stream (fun w => (highTime (observed j w):ℝ)) =
      5*(6*(j:ℝ)^3+10*(j:ℝ)^2+9*j+2)/(3*(j+2)*(2*j+1)*(8*j-3)) := by
  have hs : 1 ≤ j := by omega
  have ho : MeasurePreserving (observed j) stream (oriented j) :=
    ⟨measurable_fst.comp (scan_law hs).measurable,(physical_law hs).1⟩
  have hr : MeasurePreserving (fun w => (observed j w).1) stream (record j) :=
    ⟨measurable_fst.comp ho.measurable,(physical_law hs).2⟩
  simp only [fun w => (possible hs w).1, fun w => (possible hs w).2.1,
    fun w => (possible hs w).2.2,← high_time]
  rw [spread_pull hr (fun x => forecast j x + unitTime j),spread_pull hr finish,
    spread_pull hr (forecast j), spread_pull hr earlier,spread_pull ho (predictHigh j),
    spread_pull ho high]
  exact gains hj

assert_kernel_only switches_decode
assert_kernel_only stream_means
assert_kernel_only stream_gains
end TetraStereo.Engine.RingSaddle.Lattice.Walk
