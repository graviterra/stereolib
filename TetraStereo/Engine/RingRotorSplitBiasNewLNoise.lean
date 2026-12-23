import TetraStereo.Engine.RingRotorSplitBiasNewLTable

/-! # Zero conditional residual at each extension, including immediate exits -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

def remainder (j : ℕ) (z : Outcome) :=
  elapsed z - increment j - unitTime j * changed z

theorem noise_zero (j : ℕ) : Mean (stepLaw j) (remainder j) 0 :=
  (((mean_time j).sub (Mean.const _ (increment j))).sub
    ((mean_change j).scale (unitTime j))).transfer (fun _ => rfl) (by linarith [split_mean j])

theorem noise_changed (j : ℕ) : Mean (stepLaw j) (fun z => changed z * remainder j z) 0 := by
  apply ((mixed_change j).sub ((mean_change j).scale (increment j+unitTime j))).transfer
  · intro z
    unfold remainder changed
    split <;> ring
  ring

theorem noise_stayed (j : ℕ) :
    Mean (stepLaw j) (fun z => (1-changed z) * remainder j z) 0 :=
  ((noise_zero j).sub (noise_changed j)).transfer (fun _ => by ring) (by ring)

def latestError (j : ℕ) (s : Record) := finish s - forecast j s - unitTime j
def pastError (j : ℕ) (s : Record) := earlier s - forecast j s

theorem latest_step (j : ℕ) (x : Record × Outcome) :
    latestError (j+1) (join x) = latestError j x.1 + remainder j x.2 := by
  unfold latestError
  rw [next_finish,next_forecast]
  unfold remainder increment
  ring

theorem earlier_step (j : ℕ) (x : Record × Outcome) :
    pastError (j+1) (join x) =
      latestError j x.1 * changed x.2 + pastError j x.1 * (1-changed x.2) := by
  unfold pastError latestError
  rw [next_earlier,next_forecast]
  ring

def Marked (j : ℕ) : Prop := ∀ φ : List Bool → ℝ,
  (∃ a, Mean (record j) (fun x => φ x.2.2) a) ∧
  Mean (record j) (fun x => φ x.2.2 * latestError j x) 0 ∧
  Mean (record j) (fun x => φ x.2.2 * pastError j x) 0

theorem marked_start : Marked 1 := by
  intro φ
  refine ⟨⟨_,origin_mean _⟩,?_,?_⟩ <;>
    apply (origin_mean _).transfer (fun _ => rfl) <;>
    norm_num [latestError,pastError,origin,finish,earlier,forecast,past,unitTime]

assert_kernel_only noise_changed
assert_kernel_only earlier_step
assert_kernel_only marked_start
end TetraStereo.Engine.RingSaddle.Lattice.Walk
