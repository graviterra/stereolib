import TetraStereo.Engine.RingRotorSplitBiasNewLMirror

/-! # Maintaining the physical endpoint and its unused increments through each range extension -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

abbrev State := Record × Outcome

/-- The second component stores the sign of the most recent extension (with
the initial duration 1), while the record stores all changes of sign. -/
def proceed (z : State × Outcome) : State :=
  (join (z.1.1,z.2),toggle z.2.1 z.1.2)

theorem proceed_law {j : ℕ} (hj : 1 ≤ j) :
    MeasurePreserving proceed ((oriented j).prod (stepLaw j)) (oriented (j+1)) := by
  have h₁ := measurePreserving_prodAssoc (record j) (stepLaw 0) (stepLaw j)
  have h₂ := (MeasurePreserving.id (record j)).prod
    (Measure.measurePreserving_swap (μ := stepLaw 0) (ν := stepLaw j))
  have h₃ := MeasurePreserving.symm _
    (measurePreserving_prodAssoc (record j) (stepLaw j) (stepLaw 0))
  have h₄ : MeasurePreserving join ((record j).prod (stepLaw j)) (record (j+1)) :=
    ⟨measurable_of_countable _,(record_next hj).symm⟩
  have h₅ := h₄.skew_product (g := fun p => toggle p.2.1) (μc := stepLaw 0) (μd := stepLaw 0)
    (measurable_of_countable _) (Eventually.of_forall fun p => (toggle_fair p.2.1).map_eq)
  exact h₅.comp (h₃.comp (h₂.comp h₁))

def advance (j : ℕ) (p : State × Bits) : State × Bits :=
  let z := leg j p.1.2.1 p.2
  (proceed (p.1,z.1),z.2)

instance oriented_prob (j : ℕ) : IsProbabilityMeasure (oriented j) := by
  unfold oriented
  infer_instance

theorem advance_law {j : ℕ} (hj : 1 ≤ j) :
    MeasurePreserving (advance j) ((oriented j).prod stream) ((oriented (j+1)).prod stream) := by
  have h₁ := (MeasurePreserving.id (oriented j)).skew_product (g := fun z => leg j z.2.1)
    (μc := stream) (μd := (stepLaw j).prod stream)
    (measurable_from_prod_countable_right fun z => (leg_fair j z.2.1).measurable)
    (Eventually.of_forall fun z => (leg_fair j z.2.1).map_eq)
  have h₂ := MeasurePreserving.symm _ (measurePreserving_prodAssoc (oriented j) (stepLaw j) stream)
  exact ((proceed_law hj).prod (MeasurePreserving.id stream)).comp (h₂.comp h₁)

assert_kernel_only proceed_law
assert_kernel_only advance_law
end TetraStereo.Engine.RingSaddle.Lattice.Walk
