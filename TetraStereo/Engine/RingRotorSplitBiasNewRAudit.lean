import TetraStereo.Engine.RingRotorSplitBiasNewRVerify

/-! # Exact coverage of velocity equalities including both endpoints -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Vary.Anchor
open Profile.Block Spectral Response.Clock Wiener
open Launch.FiniteShift (standard)
open Launch (Bath)
variable {S : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {f : ℝ → ℝ} {N : ℕ → Option ℕ}
  {v α b d : ℝ} (ha : 0 < α) (hn : ∀ n, covers 1 (N n))
  {k : ℕ} {a : Fin (k+1) → ℝ}

open TopologicalSpace
local instance posMeasRAudit : MeasurableSpace C(ℝ,ℝ) := borel _
local instance posBorelRAudit : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

/-- A successful zero certificate identifies, in both directions, every actual
solution of the velocity equality on the closed observation interval. -/
theorem fitted_positions (s : ℕ → ℝ) {M : Option ℕ} (hm : covers 1 M)
    (p : Packet) {x : ℝ} (hx : 0 < x) (b d : ℝ) :
    ∀ᵐ w ∂source M, ∀ u, ¬ incomplete b d x p (fittedError ha s hm u w) →
      let Y := displayed (dividersOf p.1 b d p) x (atScale p.1 x p) (fittedError ha s hm u w)
      Set.BijOn (position x⁻¹ p Y) {i | (Y i).2.1 = 1}
        {t | t ∈ Icc b d ∧ result ha s hm u w (t*x) = u} := by
  filter_upwards [simultaneous ha s hm,(actual ha s hm).zero (b*x),
    (actual ha s hm).zero (d*x)] with w hw hl hr
  intro u hg
  rw [hw u] at hg
  have h : accounts p.1 b d x p (actualPath ha s hm w) := not_not.mp hg
  have he (t : ℝ) : actualPath ha s hm w t = 0 ↔ result ha s hm u w t = u := by
    rw [← hw u]
    change factor ha s M t * (result ha s hm u w t - u) = 0 ↔ _
    rw [mul_eq_zero,or_iff_right (factor_pos ha s hm t).ne',sub_eq_zero]
  have hs : {t | t ∈ Icc b d ∧ result ha s hm u w (t*x) = u} =
      {t | t ∈ Ioo b d ∧ actualPath ha s hm w (t*x) = 0} := by
    ext t
    simp only [mem_setOf_eq,← he]
    refine ⟨fun H => ⟨?_,H.2⟩,fun H => ⟨Ioo_subset_Icc_self H.1,H.2⟩⟩
    exact ⟨lt_of_le_of_ne H.1.1 (fun hh => hl (hh.symm ▸ H.2)),
      lt_of_le_of_ne H.1.2 (fun hh => hr (hh ▸ H.2))⟩
  rw [hw u,hs]
  exact retained_positions hx h.1 (certify ha hm hx w hg)

assert_kernel_only fitted_positions
end TetraStereo.Engine.RingSaddle.Vary.Anchor
