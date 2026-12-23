import TetraStereo.Engine.RingRotorSplitBiasNewRMoving

/-! # Compact-open convergence from the uniform rotation certificate -/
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

theorem compact_rotation {g : ℕ → C(ℝ,ℝ)} {A B R : ℕ → ℝ} {l r z x y : ℝ}
    (hL : Tendsto L atTop atTop) (hr : Tendsto (fun n => R n/L n) atTop (𝓝 z))
    (hl : l < z) (he : z < r)
    (hx : Tendsto A atTop (𝓝 x)) (hy : Tendsto B atTop (𝓝 y))
    (hh : ∀ n, ∀ s ∈ Icc (l*L n) (r*L n),
      |g n s - (leftWeight (s-R n)*A n + rightWeight (s-R n)*B n)| < width n) :
    Tendsto (fun n => translated (g n) (R n)) atTop (𝓝 (modelPath x y)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hk
  obtain ⟨u,hu⟩ := hk.bddBelow
  obtain ⟨v,hv⟩ := hk.bddAbove
  obtain ⟨h₁,h₂⟩ := margins hL hl he hr
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  filter_upwards [h₁.eventually (eventually_ge_atTop (-u)),
    h₂.eventually (eventually_ge_atTop v),Metric.tendsto_nhds.mp hx _ hp,
    Metric.tendsto_nhds.mp hy _ hp,width_limit.eventually (gt_mem_nhds hp)] with n h₁ h₂ hx hy hw
  intro t ht
  have h := hh n (R n+t) ⟨by linarith [show u ≤ t from hu ht],
    by linarith [show t ≤ v from hv ht]⟩
  rw [add_sub_cancel_left] at h
  rw [Real.dist_eq] at hx hy
  have ha : |leftWeight t*(A n-x)| < ε/3 := by
    rw [abs_mul,abs_of_nonneg (weight_bounds t).1.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bounds t).1.2).trans_lt hx
  have hb : |rightWeight t*(B n-y)| < ε/3 := by
    rw [abs_mul,abs_of_nonneg (weight_bounds t).2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bounds t).2.2).trans_lt hy
  rw [dist_comm,Real.dist_eq]
  change |g n (R n+t) - (leftWeight t*x+rightWeight t*y)| < ε
  rw [abs_lt] at h ha hb ⊢
  constructor <;> linarith

assert_kernel_only compact_rotation
end TetraStereo.Engine.RingSaddle.Vary.Anchor
