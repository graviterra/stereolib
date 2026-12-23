import TetraStereo.Engine.RingRotorSplitBiasNewLMean

/-! # Joint moments of one excursion and its change indicator -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

def elapsed (z : Outcome) := (z.2 : ℝ)
def changed (z : Outcome) : ℝ := if z.1 then 1 else 0
def chance (j : ℕ) := 1/((j:ℝ)+2)
def increment (j : ℕ) := unitTime (j+1) - unitTime j

theorem power_average (j : ℕ) {k : ℕ} (hk : k ≤ 2) :
    Mean (stepLaw j) (fun z => elapsed z^k) (moment (j+2) anyExit 1 k) := by
  have he : weighted j (fun z => elapsed z^k) =
      fun n : ℕ => (n:ℝ)^k * mass (j+2) anyExit 1 n := by
    ext n
    simp only [weighted,elapsed,stayMass]
    ring
  have h := step_integral j (f := fun z => elapsed z^k)
    (fun z => by unfold elapsed; positivity)
    (by rw [he]; exact summable_moment any_payoff (by omega) hk)
  rw [he] at h
  exact h

theorem change_average (j : ℕ) {k : ℕ} (hk : k ≤ 2) :
    Mean (stepLaw j) (fun z => elapsed z^k * changed z)
      (moment (j+2) (rightExit (j+2)) 1 k) := by
  have he : weighted j (fun z => elapsed z^k * changed z) =
      fun n : ℕ => (n:ℝ)^k * mass (j+2) (rightExit (j+2)) 1 n := by
    ext n
    simp [weighted,changed,elapsed,rightMass]
  have h := step_integral j (f := fun z => elapsed z^k * changed z)
    (fun z => by simp only [elapsed,changed]; split <;> positivity)
    (by rw [he]; exact summable_moment (right_payoff _) (by omega) hk)
  rw [he] at h
  exact h

theorem mean_time (j : ℕ) : Mean (stepLaw j) elapsed (j+1) :=
  (power_average j (by decide : 1 ≤ 2)).transfer (fun _ => pow_one _) (statistics j).2.1

theorem second_time (j : ℕ) :
    Mean (stepLaw j) (fun z => elapsed z^2) (((j:ℝ)+1)*(((j:ℝ)+2)^2-2+(j+1))/3) :=
  (power_average j (k := 2) le_rfl).transfer (fun _ => rfl) (statistics j).2.2

theorem mean_change (j : ℕ) : Mean (stepLaw j) changed (chance j) :=
  (change_average j (by decide : 0 ≤ 2)).transfer (by simp) (statistics j).1

theorem mixed_change (j : ℕ) : Mean (stepLaw j) (fun z => elapsed z*changed z)
    (chance j * (increment j+unitTime j)) := by
  apply (change_average j (by decide : 1 ≤ 2)).transfer (by simp)
  have h := delay j true
  simp only [↓reduceIte] at h
  rw [increment,← h.2,(statistics j).1]
  unfold chance
  field_simp

theorem split_mean (j : ℕ) : (j:ℝ)+1 = increment j + unitTime j * chance j := by
  unfold increment chance unitTime
  push_cast
  field_simp
  ring

assert_kernel_only mean_time
assert_kernel_only second_time
assert_kernel_only mean_change
assert_kernel_only mixed_change
end TetraStereo.Engine.RingSaddle.Lattice.Walk
