import TetraStereo.Engine.RingRotorSplitMissingTail

/-!
# The role of the missing initial position, from the driving Brownian motion

This file links the exact continuous free kinetic Langevin path to the
comparison of experiments on the actual numerical positions. The evidence
for the exact transition starts at Wiener.Process, with no transition law
or Markov property of the solution assumed. Time r after the delay ranges
over the entire nonnegative real line, with negative arguments set to the
first observation. Coordinates are in the order (position, velocity).
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing

open Wiener Filter Topology Real Set
namespace OU
open Launch Sampled Split
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
    {B : ℝ → Ω → ℝ} {t : ℝ}
variable [IsProbabilityMeasure μ] {S : Schedule Unit}

def pathLaw (μ : Measure Ω) (B : ℝ → Ω → ℝ) (t : ℝ) (x : Initial) :=
  μ.map (delayedPath B t x)

/-- Simulation appends all future forcing independently of the first
state. Conversely that first state is an evaluation of the trajectory. -/
theorem path_equivalent (H : Process μ ℱ B) (ht : 0 < t) :
    Dom (phase t) (pathLaw μ B t) ∧ Dom (pathLaw μ B t) (phase t) := by
  let P := μ.map (forcing B t)
  haveI : IsProbabilityMeasure P :=
    Measure.isProbabilityMeasure_map (forcing_meas H ht.le).aemeasurable
  constructor
  · apply (Dom.augment (phase t) P).trans
    apply Dom.map continuePath_meas
    intro x
    let X := Prod.swap ∘ endpoint B x t
    have hx : Measurable[ℱ t] X := measurable_swap.comp (endpoint_known H ht.le x)
    have hx' := hx.mono (ℱ.le _) le_rfl
    have hf := forcing_meas H ht.le
    have hi := (indepFun_iff_map_prod_eq_prod_map_map hx'.aemeasurable hf.aemeasurable).mp
      (forcing_independent H ht.le hx)
    have he : μ.map X = phase t x := phase_law H ht x
    unfold P
    rw [← he, ← hi, Measure.map_map continuePath_meas (hx'.prodMk hf)]
    exact congrArg (fun f => μ.map f) (funext (continuePath_eq H ht.le x))
  · let read := fun y : Path => (y 0).swap
    have hr : Measurable read := by unfold read; fun_prop
    apply Dom.map hr
    intro x
    rw [pathLaw,Measure.map_map hr (delayedPath_meas H ht.le x), ← phase_law H ht x]
    congr 1
    funext ω
    simp [read, delayedPath]

def firstLaw (S : Schedule Unit) (q v : ℝ) := (record S (q,v)).map (fun r => r 0 ())

/-- Launch Theorem 2.2(i). The position q is known. The numerical experiment
records only the first position. The other one sees all later exact states. -/
theorem known_strict (H : Process μ ℱ B) (h : Matched S t) (ha : S.a 0 = S.b 0) (q : ℝ) :
    dominates (firstLaw S q) (fun d => pathLaw μ B t (q,d)) ∧
    ¬ dominates (fun d => pathLaw μ B t (q,d)) (firstLaw S q) := by
  have he : firstLaw S q = single q t := funext fun d => h.first_frame ha (q,d)
  rw [he]
  obtain ⟨hs,hn⟩ := strict_advantage q h.time
  have hp := (path_equivalent H h.time).1.restrict (fun d => (q,d))
  exact ⟨hs.trans hp,fun hd => hn (hp.trans hd)⟩

/-- Launch Theorem 2.2(iii). The numerical record uses only post-launch
positions. Both components of the launch are now unknown. -/
theorem classification (H : Process μ ℱ B) (h : Matched S t) :
    (Dom (record S) (pathLaw μ B t) ↔ S.a 0 = shear t ∧ S.visible ()) ∧
    (Dom (record S) (pathLaw μ B t) → ¬ Dom (pathLaw μ B t) (record S)) := by
  obtain ⟨he,hr⟩ := path_equivalent H h.time
  have hn (hd : Dom (record S) (pathLaw μ B t)) := h.necessary (hd.trans hr)
  exact ⟨⟨hn,fun ⟨hc,hv⟩ => (h.sufficient hc hv).trans he⟩,
    fun hd hd' => h.no_reverse (hn hd).2 (he.trans hd')⟩

/-- Launch Theorem 2.2(ii), with a nonuniform midpoint tail also allowed. -/
theorem incomparable (H : Process μ ℱ B) (h : Matched S t) (ha : S.a 0 = S.b 0)
    (htail : ∀ n, S.a (n+1) = S.b (n+1)) (hα : ∀ n, 0 ≤ S.decay () (n+1))
    {C : ℝ} (hc : 0 < C) (hσ : ∀ n, |S.noise () (n+1)| ≤ C) :
    ¬ Dom (record S) (pathLaw μ B t) ∧ ¬ Dom (pathLaw μ B t) (record S) := by
  refine ⟨fun hd => ?_,fun hd => h.no_reverse (S.centered_visible () hc htail hα hσ)
    ((path_equivalent H h.time).1.trans hd)⟩
  linarith [h.split,bridge_variance_pos h.time,((classification H h).1.mp hd).1]

theorem power_tail (H : Process μ ℱ B) (h : Matched S t) {p c C : ℝ}
    (hp : S.PowerClock p) (hc : 0 < c)
    (hg : ∀ n, c ≤ S.gain () n ^ 2 ∧ S.gain () n ^ 2 ≤ C) :
    (Dom (record S) (pathLaw μ B t) ↔ S.a 0 = shear t ∧ p ≤ 1 / 2) ∧
    Tendsto (fun n => (∑ k ∈ Finset.range n, Real.log (S.ratio k)) / (n : ℝ))
      atTop (𝓝 0) := by
  rw [(classification H h).1, S.power_timing () hp hc hg]
  exact ⟨Iff.rfl, zero_log_rate hp⟩

assert_kernel_only path_equivalent
assert_kernel_only known_strict
assert_kernel_only classification
assert_kernel_only incomparable
assert_kernel_only power_tail
end OU
end TetraStereo.Engine.RingSaddle.Missing
