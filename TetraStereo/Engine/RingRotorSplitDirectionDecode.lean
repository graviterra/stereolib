import TetraStereo.Engine.RingRotorSplitDirectionStep
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # One decoder in finite dimension via a residual space of least dimension -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Directions

open Power MatrixLaunch.Model.Robust

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {b : ℕ → E →L[ℝ] ℝ} {s : ℕ → ℝ} {κ : ℝ}

open scoped InnerProductSpace

theorem minimal (h : ScalarTests μ X s κ) (hs : ∀ n, 0 ≤ s n)
    (hk : 0 ≤ κ) (hu : κ ≤ 2) (b : ℕ → E →L[ℝ] ℝ) :
    Residual μ X b (shifts (fun n => (b n).toLinearMap) hs hk hu) := by
  classical
  have ht : Residual μ X b ⊤ :=
    ⟨fun _ => 0,measurable_const,Eventually.of_forall fun _ _ => Submodule.mem_top⟩
  obtain ⟨W,hW⟩ := exists_minimalFor_of_wellFoundedLT (Residual μ X b)
    (fun V => Module.finrank ℝ V) ⟨⊤,ht⟩
  have hl : W ≤ shifts (fun n => (b n).toLinearMap) hs hk hu := by
    intro x hx
    by_contra he
    obtain ⟨V,hV,hl⟩ := sharpen hW.1 h hs hk hu ⟨x,hx⟩ he
    exact hW.not_lt hV (Submodule.finrank_lt_finrank_of_lt hl)
  obtain ⟨D,hD,hw⟩ := hW.1
  refine ⟨D,hD,?_⟩
  filter_upwards [hw] with ω he v
  exact hl (he v)

theorem universal (h : ScalarTests μ X s κ) (hs : ∀ n, 0 ≤ s n)
    (hk : 0 ≤ κ) (hu : κ ≤ 2) (b : ℕ → E →L[ℝ] ℝ) :
    let K := shifts (fun n => (b n).toLinearMap) hs hk hu
    ∃ D : (ℕ → ℝ) → Kᗮ, Measurable D ∧
      ∀ᵐ ω ∂μ, ∀ v, D (observed X b ω v) = Kᗮ.orthogonalProjection v := by
  intro K
  obtain ⟨D,hD,hw⟩ := minimal h hs hk hu b
  refine ⟨Kᗮ.orthogonalProjection ∘ D,Kᗮ.orthogonalProjection.continuous.measurable.comp hD,?_⟩
  filter_upwards [hw] with ω he v
  rw [Function.comp_apply,eq_comm,← sub_eq_zero,← map_sub,
    Submodule.orthogonalProjection_eq_zero_iff,Submodule.orthogonal_orthogonal]
  exact he v

assert_kernel_only minimal
assert_kernel_only universal
end TetraStereo.Engine.RingSaddle.Directions
