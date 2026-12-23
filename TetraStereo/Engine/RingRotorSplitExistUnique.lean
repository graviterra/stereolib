import TetraStereo.Engine.RingRotorSplitExistPath
import TetraStereo.Engine.RingRotorSplitExistCoin
import TetraStereo.Engine.RingRotorSplitDonskerGlobal

/-! # Uniqueness of the continuous Brownian law via the same two-point walk -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace TetraStereo.Engine.RingSaddle.Wiener

open Width Construction

local instance ePathMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance ePathBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

variable {Ω Ω' : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {ℱ : Filtration ℝ m} {𝒢 : Filtration ℝ m'} {B : ℝ → Ω → ℝ} {W : ℝ → Ω' → ℝ}

theorem Process.same_path_law (P : Process μ ℱ B) (Q : Process ν 𝒢 W) :
    μ.map (halfPath P) = ν.map (halfPath Q) := by
  let a (n : ℕ) : ℝ := n+1
  have ha : Tendsto a atTop atTop := tendsto_atTop_mono
    (fun n : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hs (n) : 0 < a n := by unfold a; positivity
  have he := tendsto_nhds_unique (coin_walk.global_donsker P ha hs)
    (coin_walk.global_donsker Q ha hs)
  exact congrArg Subtype.val he

/-- The scale limit is unique without choosing a particular coupling or filtration. -/
theorem canonical_law :
    ∃! ρ : ProbabilityMeasure C(ℝ,ℝ), ∃ (ν : Measure (ℚ → ℝ)),
      IsProbabilityMeasure ν ∧ ∃ (ℱ : Filtration ℝ (inferInstance : MeasurableSpace (ℚ → ℝ)))
        (B : ℝ → (ℚ → ℝ) → ℝ) (P : Process ν ℱ B), ρ.val = ν.map (halfPath P) := by
  obtain ⟨ν,hν,ℱ,B,P⟩ := exists_process
  refine ⟨⟨_,Measure.isProbabilityMeasure_map (halfPath_meas P).aemeasurable⟩,
    ⟨ν,hν,ℱ,B,P,rfl⟩,?_⟩
  rintro ρ ⟨μ,hμ,𝒢,W,Q,hρ⟩
  exact Subtype.ext (hρ.trans (Q.same_path_law P))

assert_kernel_only Process.same_path_law
assert_kernel_only canonical_law
end TetraStereo.Engine.RingSaddle.Wiener
