import TetraStereo.KernelOnly
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# What an infinite sampled record can say about a launch

Index zero is the first *observed* state, after an unobserved positive delay.
The continuation kernels can use the entire observed phase history, but must
be the same under both launches. We work with the actual countable trajectory
measure, not just each of its finite-dimensional marginals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

namespace TetraStereo.Engine.RingSaddle.Sampled

variable {E A B : Type*} [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B]

/-- Continuation from each finite prefix of observed states. -/
abbrev Future (E : Type*) [MeasurableSpace E] :=
  (n : ℕ) → Kernel (Finset.Iic n → E) E

/-- Convert ordinary one-step transitions into history kernels. -/
abbrev markovFuture (K : Kernel E E) : Future E :=
  fun n => K.comap (fun x : Finset.Iic n → E => x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

/-- Mutual absolute continuity. -/
def SameNull (μ ν : Measure E) : Prop := μ ≪ ν ∧ ν ≪ μ

/-- A shared reference measure with almost everywhere positive densities suffices. -/
theorem sameNull_density (ρ : Measure E) {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f ρ) (hg : AEMeasurable g ρ)
    (hf' : ∀ᵐ x ∂ρ, f x ≠ 0) (hg' : ∀ᵐ x ∂ρ, g x ≠ 0) :
    SameNull (ρ.withDensity f) (ρ.withDensity g) :=
  ⟨(withDensity_absolutelyContinuous ρ f).trans (withDensity_absolutelyContinuous' hg hg'),
   (withDensity_absolutelyContinuous ρ g).trans (withDensity_absolutelyContinuous' hf hf')⟩

/-- Even unrelated starting distributions are allowed when every first
transition is dominated by every other one. -/
theorem mixture_ac (K : Kernel A E) (h : ∀ a b, K a ≪ K b)
    (π ρ : Measure A) [IsProbabilityMeasure ρ] :
    K ∘ₘ π ≪ K ∘ₘ ρ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
  rw [Measure.bind_apply hs K.aemeasurable, lintegral_eq_zero_iff (K.measurable_coe hs)] at hz ⊢
  obtain ⟨b, hb⟩ := hz.exists
  exact Filter.Eventually.of_forall fun a => h a b hb

variable (K : Future E) [∀ n, IsMarkovKernel (K n)]

/-- The input is the law at the first observation, with no launch frame. -/
abbrev phase (μ : Measure E) : Measure (ℕ → E) :=
  Kernel.trajMeasure (X := fun _ => E) μ K

/-- The first marginal is preserved even by an infinite continuation. -/
theorem first_phase (μ : Measure E) : (phase K μ).map (fun x => x 0) = μ := by
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => E)
  have hz : (default : Finset.Iic (0 : ℕ)).val = 0 :=
    Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp (default : Finset.Iic (0 : ℕ)).property)
  have hf : (fun x : ℕ → E => x 0) = e ∘ frestrictLe (π := fun _ => E) (0 : ℕ) := by
    funext x
    exact congrArg x hz.symm
  rw [hf, ← Measure.map_map e.measurable (measurable_frestrictLe _), phase,
    Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  exact e.map_map_symm

/-- A sharp criterion on the infinite phase record. The reverse implication
uses one common Ionescu–Tulcea kernel on the whole record. -/
theorem phase_ac_iff {μ ν : Measure E} : phase K μ ≪ phase K ν ↔ μ ≪ ν := by
  constructor
  · intro h
    have hp := h.map (measurable_pi_apply (0 : ℕ))
    rwa [first_phase, first_phase] at hp
  · intro h
    unfold phase Kernel.trajMeasure
    exact (h.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => E)).symm.measurable).comp_right _

theorem phase_sameNull_iff {μ ν : Measure E} :
    SameNull (phase K μ) (phase K ν) ↔ SameNull μ ν := by
  unfold SameNull
  rw [phase_ac_iff, phase_ac_iff]

/-- Arbitrary measurable reports of the entire infinite record. -/
theorem report_sameNull {μ ν : Measure E} (h : SameNull μ ν)
    {f : (ℕ → E) → A} (hf : Measurable f) :
    SameNull ((phase K μ).map f) ((phase K ν).map f) := by
  obtain ⟨h₁,h₂⟩ := (phase_sameNull_iff K).mpr h
  exact ⟨h₁.map hf, h₂.map hf⟩

/-- In particular the position sequences have the same null events. -/
theorem positions_sameNull (L : Future (A × B)) [∀ n, IsMarkovKernel (L n)]
    {μ ν : Measure (A × B)} (h : SameNull μ ν) :
    SameNull ((phase L μ).map (fun x n => (x n).1))
      ((phase L ν).map (fun x n => (x n).1)) :=
  report_sameNull L h (by fun_prop)

/-- Even one-sided domination prevents a decoder from recovering two
different constants almost surely. This includes a decoder using positions
alone, composed with the position projection. -/
theorem decoder_unique {μ ν : Measure E} [IsProbabilityMeasure μ]
    (h : μ ≪ ν) {C : Type*} {decode : (ℕ → E) → C} {a b : C}
    (ha : ∀ᵐ x ∂phase K μ, decode x = a)
    (hb : ∀ᵐ x ∂phase K ν, decode x = b) : a = b := by
  have hb' := hb.filter_mono ((phase_ac_iff K).mpr h).ae_le
  obtain ⟨x, hx, hx'⟩ := (ha.and hb').exists
  exact hx.symm.trans hx'

assert_kernel_only sameNull_density
assert_kernel_only mixture_ac
assert_kernel_only first_phase
assert_kernel_only phase_ac_iff
assert_kernel_only phase_sameNull_iff
assert_kernel_only report_sameNull
assert_kernel_only positions_sameNull
assert_kernel_only decoder_unique

end TetraStereo.Engine.RingSaddle.Sampled
