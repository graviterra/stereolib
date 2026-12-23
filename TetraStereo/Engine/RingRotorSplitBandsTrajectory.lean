import TetraStereo.Engine.RingRotorSplitBandsGlobalB

/-! # Ordered roots, all derivatives, unique passages and integrated counts on one event -/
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

/-- The order of quantifiers permits arbitrarily coupled or path-dependent
clock approximations. The single exceptional set depends only on the two
fixed boundaries of the observation interval. -/
theorem Process.tracking_profiles (P : Process μ ℱ B) (hb : 0 < b) (hd : b < d) :
    ∀ᵐ ω ∂μ, ∃ A : Finset ℝ, (A : Set ℝ) = Extrema.turns (track B ω) b d ∧
      A.card = turnsSeen B b d ω ∧
      ∀ {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ} {α v : ℝ}
        (ha : 0 < α), Tracks (track B ω) S L v → Long N L v →
        let u := fun z => decide (Extrema.mark (track B ω) z = 0)
        Window (response ha S N) L b d A.card ∧
        ∃ R : ℕ → A → ℝ, (∀ i : A, Tendsto (fun n => R n i/L n) atTop (𝓝 (i:ℝ))) ∧
          Profiles (response ha S N) A u L b d R ∧
          ∀ᶠ n in atTop, StrictMono (R n) ∧
            roots (response ha S N n) (b*L n) (d*L n) = Set.range (R n) ∧
            ∀ i : A, SignedRoot (response ha S N n) (u i) (R n i) := by
  filter_upwards [P.strict_tables hb hd,P.actual] with ω hs hc
  obtain ⟨A,hA,ht,hq⟩ := hs
  refine ⟨A,hA,?_,fun {_} {_} {_} {_} {_} ha h hN => ?_⟩
  · rw [hc b d hb hd,← hA,Set.ncard_coe_finset]
  let u := fun z => decide (Extrema.mark (track B ω) z = 0)
  obtain ⟨hw,R,hr,hn⟩ := ordered_roots ha h (P.continuous ω) hN A u hd.le ht hq
  exact ⟨hw,R,hr,profiles (u:=u) ha h (P.continuous ω) hN (fun i => ht i i.2) hq hr
    (hn.mono fun _ hn i => (hn.2.2 i).1),hn⟩

assert_kernel_only Process.tracking_profiles
end TetraStereo.Engine.RingSaddle.Wiener
