import TetraStereo.Engine.RingRotorSplitBiasNewRCompact

/-! # Log-ratio marks and asymptotically interchangeable cells -/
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

theorem location {l r R D : ℕ → ℝ} {u v z x : ℝ} (hL : Tendsto L atTop atTop)
    (hp : ∀ n, 0 < L n) (hr : Tendsto (fun n => R n/L n) atTop (𝓝 z))
    (hd : Tendsto D atTop (𝓝 x)) (hl : Tendsto l atTop (𝓝 u))
    (he : Tendsto r atTop (𝓝 v)) (hu : u < z) (hv : z < v) :
    ∀ᶠ n in atTop, ∀ t : ℝ, |t-R n-D n| < width n →
      t ∈ Ioo (l n * L n) (r n * L n) := by
  have hx := (hr.add (hd.div_atTop hL)).sub (width_limit.div_atTop hL)
  have hy := (hr.add (hd.div_atTop hL)).add (width_limit.div_atTop hL)
  rw [add_zero,sub_zero] at hx
  rw [add_zero,add_zero] at hy
  filter_upwards [hl.eventually_lt hx hu,hy.eventually_lt he hv] with n hn hm t ht
  rw [← add_div,← sub_div,lt_div_iff₀ (hp n)] at hn
  rw [← add_div,← add_div,div_lt_iff₀ (hp n)] at hm
  rw [abs_lt] at ht
  constructor <;> linarith

theorem ratio_limit {A B : ℕ → ℝ} {x y : ℝ}
    (hx : Tendsto A atTop (𝓝 x)) (hy : Tendsto B atTop (𝓝 y)) (hu : x ≠ 0) (hv : y ≠ 0) :
    Tendsto (fun n => Real.log (|A n/B n|)) atTop (𝓝 (Real.log (|x/y|))) :=
  ((hx.div hy hv).abs).log (abs_ne_zero.mpr (div_ne_zero hu hv))

theorem marked_limit {A B P : ℕ → ℝ} {x y : ℝ}
    (hx : Tendsto A atTop (𝓝 x)) (hy : Tendsto B atTop (𝓝 y)) (hu : x ≠ 0) (hv : y ≠ 0)
    (hp : ∀ n, A n * B n < 0 → |P n-Real.log (|A n/B n|)| < width n) :
    Tendsto (fun n => if A n * B n < 0 then ((1:ℝ),P n) else (0,0)) atTop
      (𝓝 (if x*y < 0 then (1,Real.log (|x/y|)) else (0,0))) := by
  have hm := hx.mul hy
  rcases lt_or_gt_of_ne (mul_ne_zero hu hv) with h|h
  · rw [if_pos h]
    have hg := hm.eventually (gt_mem_nhds h)
    have hr := ratio_limit hx hy hu hv
    have ht : Tendsto P atTop (𝓝 (Real.log (|x/y|))) := by
      have h₁ := hr.sub width_limit
      have h₂ := hr.add width_limit
      rw [sub_zero] at h₁
      rw [add_zero] at h₂
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
      · filter_upwards [hg] with n hn
        linarith [(abs_lt.mp (hp n hn)).1]
      filter_upwards [hg] with n hn
      linarith [(abs_lt.mp (hp n hn)).2]
    refine (tendsto_const_nhds.prodMk_nhds ht).congr' ?_
    filter_upwards [hg] with n hn using (if_pos hn).symm
  rw [if_neg h.not_gt]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm.eventually (lt_mem_nhds h)] with n hn using (if_neg hn.not_gt).symm

assert_kernel_only location
assert_kernel_only marked_limit
end TetraStereo.Engine.RingSaddle.Vary.Anchor
