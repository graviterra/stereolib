import TetraStereo.Engine.RingRotorSplitMatrixStampLaw

/-! # Numerical comparisons with an arbitrarily short cluster after the delay -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Stamp

variable {ι : Type}

open TetraStereo.Engine.RingSaddle
open Missing Missing.OU Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
    {B : ℝ → Ω → ℝ} {t : ℝ} {u : ℕ → ℝ}

open Launch Sampled

variable [IsProbabilityMeasure μ] {S : Schedule Unit}

theorem known (H : Process μ ℱ B) (h : Matched S t) (ha : S.a 0 = S.b 0)
    (hu : Accumulates u) (q : ℝ) :
    dominates (firstLaw S q) (fun d => sampleLaw μ B t u (q,d)) ∧
    ¬ dominates (fun d => sampleLaw μ B t u (q,d)) (firstLaw S q) := by
  obtain ⟨_,hr⟩ := sample_future H h.time hu
  obtain ⟨ha,hb⟩ := known_strict H h ha q
  exact ⟨ha.trans (hr.restrict (fun d => (q,d))),
    fun h' => hb ((hr.restrict (fun d => (q,d))).trans h')⟩

theorem two_unknowns (H : Process μ ℱ B) (h : Matched S t) (hu : Accumulates u) :
    (Dom (record S) (sampleLaw μ B t u) ↔ S.a 0 = shear t ∧ S.visible ()) ∧
    (Dom (record S) (sampleLaw μ B t u) → ¬ Dom (sampleLaw μ B t u) (record S)) := by
  obtain ⟨hf,hr⟩ := sample_future H h.time hu
  obtain ⟨ha,hb⟩ := classification H h
  exact ⟨⟨fun he => ha.mp (he.trans hf), fun hr' => (ha.mpr hr').trans hr⟩,
    fun he he' => hb (he.trans hf) (hr.trans he')⟩

theorem midpoint (H : Process μ ℱ B) (h : Matched S t) (hu : Accumulates u)
    (ha : S.a 0 = S.b 0) (htail : ∀ n, S.a (n+1) = S.b (n+1))
    (hα : ∀ n, 0 ≤ S.decay () (n+1)) {C : ℝ} (hc : 0 < C)
    (hσ : ∀ n, |S.noise () (n+1)| ≤ C) :
    ¬ Dom (record S) (sampleLaw μ B t u) ∧ ¬ Dom (sampleLaw μ B t u) (record S) := by
  obtain ⟨hf,hr⟩ := sample_future H h.time hu
  obtain ⟨ha,hb⟩ := incomparable H h ha htail hα hc hσ
  exact ⟨fun he => ha (he.trans hf), fun he => hb (hr.trans he)⟩

assert_kernel_only known
assert_kernel_only two_unknowns
assert_kernel_only midpoint
end TetraStereo.Engine.RingSaddle.Split.Stamp
