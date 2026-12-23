import TetraStereo.Engine.RingRotorSplitBiasNewLRestart

/-! # Exits from both endpoint orientations using raw increments from the same stream -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

/-- True is an upward physical increment. Starting at the top reverses the
increment sign in the local coordinates pointing toward the other endpoint. -/
def adjust (top b : Bool) := if top then !b else b
def mirror (top : Bool) (w : Bits) : Bits := fun i => adjust top (w i)

theorem mirror_fair (q : Bool) : MeasurePreserving (mirror q) stream stream := by
  have hq : Measurable (adjust q) := measurable_of_countable _
  have h : coin.map (adjust q) = coin := by
    apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply hq (measurableSet_singleton _)]
    cases q <;> cases b <;> simp [coin,adjust]
  refine ⟨measurable_pi_lambda _ fun i => hq.comp (measurable_pi_apply i),?_⟩
  have ht := Measure.infinitePi_map_pi (fun _ : ℕ => coin) (fun _ => hq)
  simp only [h] at ht
  exact ht

def leg (j : ℕ) (q : Bool) (w : Bits) :=
  let k := trial j (mirror q w)
  (k,drop k.2 w)

theorem leg_fair (j : ℕ) (q : Bool) :
    MeasurePreserving (leg j q) stream ((stepLaw j).prod stream) := by
  have h := ((MeasurePreserving.id (stepLaw j)).prod (mirror_fair q)).comp
    ((split_exit j).comp (mirror_fair q))
  convert h using 1
  ext w
  · rfl
  · rfl
  cases q <;> simp [Function.comp,leg,splitAtExit,mirror,adjust,drop]

theorem first_trial (w : Bits) : trial 0 w = (w 0,1) := by
  apply trial_eq
  change hit 2 1 1 (take 1 w) = some (w 0)
  cases h : w 0 <;> simp [hit,take,h]

def toggle (b : Bool) (k : Outcome) : Outcome := (adjust b k.1,k.2)

theorem toggle_fair (b : Bool) : MeasurePreserving (toggle b) (stepLaw 0) (stepLaw 0) := by
  have h : MeasurePreserving (trial 0) stream (stepLaw 0) :=
    (measurePreserving_fst (μ := stepLaw 0) (ν := stream)).comp (split_exit 0)
  have hm : Measurable (toggle b) := measurable_of_countable _
  have he : toggle b ∘ trial 0 = trial 0 ∘ mirror b := by
    ext w <;> simp [Function.comp,first_trial,toggle,mirror]
  refine ⟨hm,?_⟩
  rw [← h.map_eq, Measure.map_map hm h.measurable,he,
    ← Measure.map_map h.measurable (mirror_fair b).measurable, (mirror_fair b).map_eq]

assert_kernel_only first_trial
assert_kernel_only leg_fair
assert_kernel_only toggle_fair
end TetraStereo.Engine.RingSaddle.Lattice.Walk
