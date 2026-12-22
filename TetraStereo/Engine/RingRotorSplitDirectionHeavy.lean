import TetraStereo.Engine.RingRotorSplitPowerShifts
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A compact set of directions with infinite observation weight -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Directions


theorem heavy {E : Type*} [MetricSpace E] {K : Set E} (hk : IsCompact K)
    {z : ℕ → E} {w : ℕ → ℝ} (hp : ∀ i, 0 ≤ w i)
    (hz : ∀ i, 0 < w i → z i ∈ K) (hd : ¬ Summable w) :
    ∃ a ∈ K, ∀ r : ℝ, 0 < r → ¬ Summable ((z ⁻¹' Metric.ball a r).indicator w) := by
  classical
  by_contra! hc
  have he (a : K) : ∃ r : ℝ, 0 < r ∧ Summable ((z ⁻¹' Metric.ball a.val r).indicator w) :=
    hc a a.property
  choose r hr hu using he
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun a : K => Metric.ball a.val (r a))
    (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr
      ⟨⟨x,hx⟩,Metric.mem_ball_self (hr _)⟩)
  apply hd
  have ht : Summable (fun i => ∑ a ∈ s, (z ⁻¹' Metric.ball a.val (r a)).indicator w i) :=
    summable_sum fun a _ => hu a
  apply Summable.of_nonneg_of_le hp _ ht
  intro i
  have hm (a : K) (_ : a ∈ s) : 0 ≤ (z ⁻¹' Metric.ball a.val (r a)).indicator w i :=
    by unfold Set.indicator; split; exact hp i; exact le_rfl
  rcases (hp i).eq_or_lt with hi|hi
  · exact hi.ge.trans (sum_nonneg hm)
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hs (hz i hi))
  obtain ⟨ha',ha''⟩ := Set.mem_iUnion.mp ha
  apply le_trans _ (single_le_sum hm ha')
  exact le_of_eq (Set.indicator_of_mem (show i ∈ z ⁻¹' Metric.ball a.val (r a) from ha'') w).symm

assert_kernel_only heavy
end TetraStereo.Engine.RingSaddle.Directions
