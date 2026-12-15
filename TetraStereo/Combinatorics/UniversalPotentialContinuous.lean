import TetraStereo.Combinatorics.UniversalPotentialFinite
import TetraStereo.Combinatorics.UniversalEnergyTopology

/-!
# Continuity along admissible placements

The total candidate value is continuous at each admissible input. This
also applies at a zero radicand. The assertion does not claim openness or
closedness of the domain, or differentiability at its boundary.
-/
namespace TetraStereo.Combinatorics.Universal.Potential
variable {α : Type}

theorem continuousAt_val (p : Potential α) {ρ : α → ℝ} (h : p.Defined ρ) :
    ContinuousAt p.val ρ := by
  induction p with
  | poly e => exact (Energy.continuous_eval e).continuousAt
  | unary op a ih =>
    obtain ⟨ha,_⟩ := h
    cases op with
    | sqrt => exact (ih ha).sqrt
    | pow n => exact (ih ha).pow n
  | bin op a b l r =>
    obtain ⟨ha,hb,hg⟩ := h
    cases op with
    | add => exact (l ha).add (r hb)
    | sub => exact (l ha).sub (r hb)
    | mul => exact (l ha).mul (r hb)
    | div => exact (l ha).div (r hb) hg

theorem continuousOn_val (p : Potential α) : ContinuousOn p.val {ρ | p.Defined ρ} :=
  fun _ h => (p.continuousAt_val h).continuousWithinAt

theorem continuous_along {X : Type} [TopologicalSpace X] (p : Potential α)
    {x : X → α → ℝ} (hx : Continuous x) (h : ∀ t, p.Defined (x t)) :
    Continuous (p.val ∘ x) :=
  continuous_iff_continuousAt.mpr fun t => (p.continuousAt_val (h t)).comp hx.continuousAt

/-- No continuity assumption on the chosen gate witnesses is needed. -/
theorem continuous_readout {X : Type} [TopologicalSpace X] (p : Potential α)
    {x : X → α → ℝ} {s : X → p.Aux → ℝ} (hx : Continuous x)
    (h : ∀ t, p.finiteGraph.Holds (Sum.elim (x t) (s t))) :
    Continuous (fun t => p.finiteOutput.eval (Sum.elim (x t) (s t))) := by
  have v (t : X) := p.finite_sound _ _ (h t)
  rw [show (fun t => p.finiteOutput.eval (Sum.elim (x t) (s t))) = p.val ∘ x from
    funext fun t => (v t).2.symm]
  exact p.continuous_along hx (fun t => (v t).1)

assert_kernel_only continuousAt_val
assert_kernel_only continuousOn_val
assert_kernel_only continuous_along
assert_kernel_only continuous_readout

end TetraStereo.Combinatorics.Universal.Potential
