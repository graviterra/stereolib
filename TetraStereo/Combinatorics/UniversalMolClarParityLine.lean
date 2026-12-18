import TetraStereo.Combinatorics.UniversalMolClarParityRank
import Mathlib.Analysis.Calculus.MeanValue

/-! # A flat direction contradicts an isolated fiber -/
namespace TetraStereo.Clar.Parity
open Metric Filter
open scoped Classical Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flat {F : E → E} {y v : E} (single : ∀ᶠ z in 𝓝 y, F z = F y → z = y)
    (small : ∀ᶠ z in 𝓝 y, ∃ D : E →L[ℝ] E, HasFDerivAt F D z ∧ D v = 0) :
    v = 0 := by
  let g (t : ℝ) := y + t • v
  have dg (t) : HasDerivAt g v t := by
    simpa only [g,one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
  have g0 : g 0 = y := by simp [g]
  have lim : Tendsto g (𝓝 0) (𝓝 y) := g0 ▸ (dg 0).continuousAt.tendsto
  obtain ⟨ε,p,b⟩ := Metric.eventually_nhds_iff.mp (lim.eventually (single.and small))
  have der (t : ℝ) (u : t ∈ ball 0 ε) : HasDerivAt (F ∘ g) 0 t := by
    obtain ⟨D,d,k⟩ := (b u).2
    rw [←k]
    exact d.comp_hasDerivAt _ (dg t)
  have mid : ε/2 ∈ ball (0:ℝ) ε := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos p)]
    exact half_lt_self p
  have eq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun t u => (der t u).differentiableAt.differentiableWithinAt)
    (fun {t} u => (der t u).deriv) mid (mem_ball_self p)
  have e : g (ε/2) = y := (b mid).1 (by rw [←g0];exact eq)
  unfold g at e
  exact (smul_eq_zero.mp (add_left_cancel (e.trans (add_zero y).symm))).resolve_left (half_pos p).ne'

assert_kernel_only flat
end
end TetraStereo.Clar.Parity
