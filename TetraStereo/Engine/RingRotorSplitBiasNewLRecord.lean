import TetraStereo.Engine.RingRotorSplitBiasNewLPaid

/-! # Independent restart construction and the first-visit tie convention -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}
scoped instance recordBits : MeasurableSpace (List Bool) := ⊤
scoped instance recordBitsAtoms : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

/-- For positive range, store the completion time, the first time
of the opposite extremum, and the reverse chronological list of turns. -/
abbrev Record := ℕ × ℕ × List Bool

def origin : Record := (1,0,[])

def join (x : Record × Outcome) : Record :=
  (x.1.1+x.2.2,if x.2.1 then x.1.1 else x.1.2.1,x.2.1 :: x.1.2.2)

/-- At an extension the current endpoint is placed at position one.
A right exit changes side. Each new experiment uses fresh fair words. -/
def record : ℕ → Measure Record
  | 0 => Measure.dirac (0,0,[])
  | 1 => Measure.dirac origin
  | n+2 => ((record (n+1)).prod (stepLaw (n+1))).map join

theorem record_next (hj : 1 ≤ i) :
    record (i+1) = ((record i).prod (stepLaw i)).map join := by
  cases i with
  | zero => omega
  | succ _ => rw [record]

instance record_prob (j : ℕ) : IsProbabilityMeasure (record j) := by
  induction j with
  | zero => rw [record]; infer_instance
  | succ j ih =>
    cases j with
    | zero => rw [record]; infer_instance
    | succ j =>
      rw [record]
      exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

def finish (s : Record) := (s.1:ℝ)
def earlier (s : Record) := (s.2.1:ℝ)
def past : ℕ → List Bool → ℝ
  | 0, _ => 0
  | _+1, [] => 0
  | j+1, b::bs => past j bs + if b then unitTime j else 0

def forecast (j : ℕ) (s : Record) := past j s.2.2

theorem next_finish (x : Record × Outcome) :
    finish (join x) = finish x.1 + elapsed x.2 := by simp [finish,join,elapsed]

theorem next_earlier (x : Record × Outcome) :
    earlier (join x) = finish x.1 * changed x.2 + earlier x.1 * (1-changed x.2) := by
  simp only [earlier,join,finish,changed]
  split <;> simp

theorem next_forecast (j : ℕ) (x : Record × Outcome) :
    forecast (j+1) (join x) = forecast j x.1 + unitTime j * changed x.2 := by
  simp only [forecast,join,past,changed]
  split <;> simp

theorem Mean.step {j : ℕ} {f : Record × Outcome → ℝ} {g : Record → ℝ} {a b : ℝ}
    (h : Mean ((record j).prod (stepLaw j)) f a)
    (hj : 1 ≤ j) (he : ∀ x, f x = g (join x)) (hb : a = b) :
    Mean (record (j+1)) g b := by
  rw [record_next hj]
  exact h.push (measurable_of_countable _) (measurable_of_countable _) he hb

assert_kernel_only record_next
assert_kernel_only next_earlier
assert_kernel_only next_forecast
end TetraStereo.Engine.RingSaddle.Lattice.Walk
