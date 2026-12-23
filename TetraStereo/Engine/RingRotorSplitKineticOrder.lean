import TetraStereo.Engine.RingRotorSplitKineticGap
import TetraStereo.Engine.RingRotorSplitMissing

/-! # Strict Blackwell order for a numerical frame, the full delayed path and a uniform grid -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Kinetic
open Wiener Sampled Missing Missing.OU Launch Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ → Ω → ℝ} {s t : ℝ}

def restrictGrid (t : ℝ) (y : Missing.OU.Path) (j : ℕ) := (y (j*t)).1

omit [IsProbabilityMeasure μ] in
theorem sample_map (H : Wiener.Process μ ℱ B) (ht : 0 < t) (q v : ℝ) :
    (pathLaw μ B t (q,v)).map (restrictGrid t) = observation μ B q t v := by
  have hm : Measurable (restrictGrid t) := measurable_pi_lambda _ fun j =>
    (measurable_pi_apply (j*t)).fst
  rw [pathLaw,observation,Measure.map_map hm (delayedPath_meas H ht.le _)]
  congr 1
  ext ω j
  simp only [Function.comp_apply,restrictGrid,delayedPath,sample,state,
    max_eq_left (by positivity : 0 ≤ (j:ℝ)*t),Nat.cast_add,Nat.cast_one,add_one_mul,
    add_comm t]

theorem path_strict (H : Wiener.Process μ ℱ B) (ht : 0 < t) (q : ℝ) :
    dominates (fun v => pathLaw μ B t (q,v)) (observation μ B q t) ∧
    ¬ dominates (observation μ B q t) (fun v => pathLaw μ B t (q,v)) := by
  have hm : Measurable (restrictGrid t) := measurable_pi_lambda _ fun j =>
    (measurable_pi_apply (j*t)).fst
  refine ⟨dominates.map hm (sample_map H ht q),?_⟩
  intro hd
  have he : dominates (observation μ B q t) (delayed q t) :=
    hd.trans ((path_equivalent H ht).2.restrict (fun v => (q,v)))
  obtain ⟨S,hS⟩ := delayed_experiment q ht
  have hi := infinite_model H ht q
  haveI (v : ℝ) : IsProbabilityMeasure (observation μ B q t v) := hi.prob v
  exact (grid_lt_phase ht).not_ge (hi.dominates_le hS he)

theorem strict_chain {S : Split.Schedule Unit} (H : Wiener.Process μ ℱ B)
    (h : Matched S t) (ha : S.a 0 = S.b 0) (q : ℝ) :
    let full := fun v => pathLaw μ B t (q,v)
    let gridLaw := observation μ B q t
    (dominates (firstLaw S q) full ∧ ¬ dominates full (firstLaw S q)) ∧
    (dominates full gridLaw ∧ ¬ dominates gridLaw full) ∧
    (dominates (firstLaw S q) gridLaw ∧ ¬ dominates gridLaw (firstLaw S q)) := by
  have h₁ := known_strict H h ha q
  have h₂ := path_strict H h.time q
  exact ⟨h₁,h₂,h₁.1.trans h₂.1,fun hd => h₂.2 (hd.trans h₁.1)⟩

assert_kernel_only path_strict
assert_kernel_only strict_chain
end TetraStereo.Engine.RingSaddle.Kinetic
