import TetraStereo.Engine.RingRotorSplitRecordsReflect
import TetraStereo.Engine.RingRotorSplitPoissonBrownian

/-! # The strict switch and quiet record tables hold simultaneously almost surely -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Wiener
open BrownianPath

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t u : ℝ} [IsProbabilityMeasure μ]

open Profile.Block

variable {b d : ℝ}

theorem Process.strict_tables (P : Process μ ℱ B) (hb : 0 < b) (hd : b < d) :
    ∀ᵐ ω ∂μ, ∃ A : Finset ℝ, (A : Set ℝ) = Extrema.turns (track B ω) b d ∧
      (∀ z ∈ A, z ∈ Ioo b d ∧
        SignedTurn (track B ω) z (decide (Extrema.mark (track B ω) z = 0))) ∧
      ∀ z ∈ Icc b d, z ∉ A → SteadyAt (track B ω) z := by
  filter_upwards [P.path,P.lone,P.reflected_clock.lone,P.no_fixed_turn b,P.no_fixed_turn d]
    with ω hf hp hn h₁ h₂
  let A := (hf.turns_finite hb hd.le).toFinset
  have he : (A : Set ℝ) = Extrema.turns (track B ω) b d := Set.Finite.coe_toFinset _
  refine ⟨A,he,?_,?_⟩
  · intro z hz
    have hz' : z ∈ Extrema.turns (track B ω) b d := by rw [← he]; exact hz
    obtain ⟨⟨hl,hr⟩,hs⟩ := hz'
    exact ⟨⟨lt_of_le_of_ne hl (fun e => h₁ (e.symm ▸ hs)),hr⟩,signed_of_switch hf hp hn hs⟩
  · intro z hz hz'
    refine steady_of_no_switch hf hp hn (hb.trans_le hz.1) fun hs => hz' ?_
    change z ∈ (A : Set ℝ)
    rw [he]
    exact ⟨⟨hz.1,lt_of_le_of_ne hz.2 (fun e => h₂ (e ▸ hs))⟩,hs⟩

assert_kernel_only Process.strict_tables
end TetraStereo.Engine.RingSaddle.Wiener
