import TetraStereo.Engine.RingRotorSplitConcaveGain

/-!
# A finite-displacement speed limit, including the infinite schedule
At two inverse variances differing by a factor k, neither the odds nor their
reciprocal can increase by more than k. The resulting sharp variation bound
is valid without a second derivative or spectral representation.
-/

set_option autoImplicit false
noncomputable section
open Set Real
namespace TetraStereo.Engine.RingSaddle.Bridge.Scale

variable {g : ℝ → ℝ} {x k u v : ℝ}

private theorem denom (hu : u ∈ Icc (0:ℝ) 1) (hk : 0 < k) :
    0 < 1 + u * (1/k-1) := by
  rcases hu.1.eq_or_lt with he|he
  · simp [← he]
  · linarith only [hu.2,mul_pos he (one_div_pos.mpr hk)]

private theorem cross (hu : u ∈ Icc (0:ℝ) 1) (hk : 1 < k)
    (h : 1/(1 + u*(1/k-1)) ≤ 1 + v*(k-1)) :
    u*(1-v) ≤ k*v*(1-u) := by
  have hk' := one_pos.trans hk
  rw [div_le_iff₀ (denom hu hk')] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hk)
  linarith only [h]

namespace Shape

/-- Division-free odds bounds include the endpoint cases of slopes zero or one. -/
theorem odds (h : Shape g) (hx : 0 < x) (hg : 0 < g x) (hk : 1 ≤ k) :
    let u := response g x
    let v := response g (k*x)
    v * (1-u) ≤ k*u*(1-v) ∧ u * (1-v) ≤ k*v*(1-u) := by
  rcases hk.eq_or_lt with he|hk
  · simp [← he]
  have hk' := one_pos.trans hk
  have hy := mul_pos hk' hx
  have hgy := hg.trans_le (h.monotone hx (le_mul_of_one_le_left hx.le hk.le))
  have ha := h.sharp hx hg hk'
  have hb := h.sharp hy hgy (inv_pos.mpr hk')
  rw [inv_mul_cancel_left₀ hk'.ne', show 1/k⁻¹ = k by simp,← one_div k] at hb
  have hu := h.bounds hx
  have hv := h.bounds hy
  have h1 : 1/(1 + response g (k*x)*(1/k-1)) ≤ g (k*x) / g x := by
    rw [div_le_div_iff₀ (denom hv hk') hg]
    simpa [mul_comm] using (div_le_iff₀ hgy).mp hb.2
  have h2 : g (k*x)/g x ≤ 1 + response g (k*x)*(k-1) := by
    have hp : 0 < 1 + response g (k*x)*(k-1) :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg hv.1 (sub_pos.mpr hk).le)
    rw [div_le_iff₀ hg]
    simpa [mul_comm] using (div_le_div_iff₀ hp hgy).mp hb.1
  exact ⟨cross hv hk (h1.trans ha.2), cross hu hk (ha.1.trans h2)⟩

private theorem variation (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hk : 1 ≤ k) (hb : v*(1-u) ≤ k^2*u*(1-v)) :
    v-u ≤ (k-1)/(k+1) := by
  have hq : 4*(v-u) ≤ (k^2-1)*(1-(v-u))^2 := by
    have hn : 0 ≤ k^2-1 := by nlinarith
    linarith only [hb, mul_nonneg hn (sq_nonneg (u+v-1))]
  have hl : 0 < k+1-(k-1)*(v-u) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ 1-(v-u) by linarith [hv.2,hu.1])]
  rw [le_div_iff₀ (show 0 < k+1 by linarith)]
  apply le_of_mul_le_mul_left _ hl
  linarith only [hq]

/-- Between x and b²x the sharp uniform change is at most (b-1)/(b+1). -/
theorem speed (h : Shape g) (hx : 0 < x) (hg : 0 < g x) (hk : 1 ≤ k) :
    |response g (k^2*x) - response g x| ≤ (k-1)/(k+1) := by
  have hu := h.bounds hx
  have hv := h.bounds (show 0 < k^2*x by positivity)
  have hb := h.odds hx hg (show 1 ≤ k^2 by nlinarith)
  exact abs_sub_le_iff.mpr ⟨variation hu hv hk hb.1, variation hv hu hk hb.2⟩

/-- A half-response crossing has a logistic envelope on either side. -/
theorem half (h : Shape g) (hx : 0 < x) (hg : 0 < g x) (hk : 1 ≤ k)
    (he : response g x = 1/2) :
    response g (k*x) ∈ Icc (1/(1+k)) (k/(1+k)) := by
  have hb := h.odds hx hg hk
  dsimp only at hb
  rw [he] at hb
  have hp : 0 < 1+k := by linarith
  exact ⟨(div_le_iff₀ hp).mpr (by linarith [hb.2]),(le_div_iff₀ hp).mpr (by linarith [hb.1])⟩

end Shape

/-- The one-row schedule is extremal, for every non-cancelling drift. -/
theorem single {a r e : ℝ} (hne : r+a ≠ 0) (he : 0 ≤ e) (hx : 0 < x) :
    response (value a [(r,e)]) x = e/(x+e) := by
  have heq (t : ℝ) (ht : 0 < t) :
      value a [(r,e)] t = (r+a)^2 * (t/(t+e)) := by
    simp [value,precision,step]
    field_simp
  have hd : HasDerivAt (value a [(r,e)]) ((r+a)^2 * ((1*(x+e)-x*1)/(x+e)^2)) x := by
    have hr := (((hasDerivAt_id' x).div ((hasDerivAt_id' x).add_const e)
      (by positivity : x+e ≠ 0)).const_mul ((r+a)^2))
    apply hr.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact heq y hy
  rw [response,hd.deriv,heq x hx]
  field_simp
  ring

theorem speed_attained {a r : ℝ} (hne : r+a ≠ 0) (hk : 1 ≤ k) :
    |response (value a [(r,k)]) (k^2) - response (value a [(r,k)]) 1| = (k-1)/(k+1) := by
  have hk' := zero_lt_one.trans_le hk
  rw [single hne hk'.le (by positivity),single hne hk'.le one_pos]
  rw [show k/(k^2+k) - k/(1+k) = -((k-1)/(k+1)) by field_simp; ring,abs_neg,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hk) (by positivity))]

assert_kernel_only speed_attained
assert_kernel_only Shape.odds
assert_kernel_only Shape.speed
assert_kernel_only Shape.half
end TetraStereo.Engine.RingSaddle.Bridge.Scale
end
