import TetraStereo.Engine.RingRotorSplitRecordsBrownian

/-! # Simultaneous ordered Brownian switch and mass limits for every tracking clock -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t u : ℝ} [IsProbabilityMeasure μ]

open Profile.Block Response.Clock
variable {b d : ℝ}

/-- On one event of probability one the result holds simultaneously for
every deterministic sequence tracking the realized path. In particular
there is no need to give the clock approximants any independence. -/
theorem Process.tracking_limits (P : Process μ ℱ B) (hb : 0 < b) (hd : b < d) :
    ∀ᵐ ω ∂μ, ∃ A : Finset ℝ, (A : Set ℝ) = Extrema.turns (track B ω) b d ∧
      A.card = turnsSeen B b d ω ∧
      ∀ {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ} {α v : ℝ}
        (ha : 0 < α), Tracks (track B ω) S L v → Long N L v →
        Window (response ha S N) L b d A.card ∧
        ∃ R : ℕ → A → ℝ, (∀ i : A, Tendsto (fun n => R n i/L n) atTop (𝓝 (i:ℝ))) ∧
          ∀ᶠ n in atTop, StrictMono (R n) ∧
            roots (response ha S N n) (b*L n) (d*L n) = Set.range (R n) ∧
            ∀ i : A, SignedRoot (response ha S N n)
              (decide (Extrema.mark (track B ω) i = 0)) (R n i) := by
  filter_upwards [P.strict_tables hb hd,P.actual] with ω hs hc
  obtain ⟨A,hA,ht,hq⟩ := hs
  refine ⟨A,hA,?_,fun {_} {_} {_} {_} {_} ha h hN => ?_⟩
  · rw [hc b d hb hd,← hA,Set.ncard_coe_finset]
  exact ordered_roots ha h (P.continuous ω) hN A
    (fun z => decide (Extrema.mark (track B ω) z = 0)) hd.le ht hq

assert_kernel_only Process.tracking_limits
end TetraStereo.Engine.RingSaddle.Wiener
