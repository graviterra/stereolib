import TetraStereo.Engine.RingRotorSplitMissingPrefixes

/-!
# Necessity of the first drift and tail conditions

If the first drift is wrong, follow a line preserving the pre-thermostat
position. A finite tail is ruled out even for the right drift. Along one
explicit direction the entire numerical record has strictly less information
than the exact terminal velocity alone.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Missing
open Launch Sampled Split GaussianBound

open Filter Topology

variable {S : Schedule Unit} {t : ℝ}

theorem Matched.comparison (h : Matched S t) (hd : Dom (record S) (phase t))
    {u j : ℝ} (hj : Tendsto (strength S u) atTop (𝓝 j)) :
    vGain t ^ 2 + qSlope S t u ^ 2 ≤ j := by
  obtain ⟨s,hs⟩ := h.prefix u
  obtain ⟨r,hr⟩ := h.phase_line u
  haveI := h.stream_prob u
  apply (hs.of_limit hj).dominates_le hr
  exact (stream_dominates S u).trans (hd.restrict (line S u))

theorem Matched.first_required (h : Matched S t) (hd : Dom (record S) (phase t)) :
    S.a 0 = shear t := by
  have lim : Tendsto (strength S 0) atTop (𝓝 (vGain t ^ 2)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simp only [h.strength_succ, zero_div, add_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact tendsto_const_nhds
  have hz : qSlope S t 0 = 0 := by
    nlinarith [h.comparison hd lim]
  have he := (div_eq_zero_iff.mp hz).resolve_right h.hq.ne'
  linarith

def tailWeight (S : Schedule Unit) := ∑' k, S.exposure () k ^ 2

theorem Matched.finite_limit (h : Matched S t) (hv : ¬ S.visible ()) (u : ℝ) :
    Tendsto (strength S u) atTop
      (𝓝 ((vGain t + u / (S.b 0 * noiseV t))^2 + (u / S.b 0)^2 * tailWeight S)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hs : Summable (fun n => S.exposure () n ^ 2) := not_not.mp hv
  simp only [h.strength_succ]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul hs.hasSum.tendsto_sum_nat)

/-- Worst loss against the exact terminal velocity. The information gap
is positive for every finite tail, even when its weight is very large. -/
theorem loss_identity {b σ z H : ℝ} (hb : 0 < b) (hs : 0 < σ) (hh : 0 ≤ H) :
    let u := -z*b*σ/(1+σ^2*H)
    (z + u/(b*σ))^2 + (u/b)^2 * H = z^2 - z^2/(1+σ^2*H) := by
  have hp : 0 < 1+σ^2*H := by positivity
  dsimp only
  field_simp
  ring

theorem Matched.tail_required (h : Matched S t) (hd : Dom (record S) (phase t)) :
    S.visible () := by
  by_contra hfin
  let u := -vGain t * S.b 0 * noiseV t / (1 + noiseV t ^ 2 * tailWeight S)
  have hh : 0 ≤ tailWeight S := tsum_nonneg fun _ => sq_nonneg _
  have hb := h.comparison hd (h.finite_limit hfin u)
  have hz : 0 < vGain t := div_pos (Real.exp_pos _) h.hv
  have hp : 0 < vGain t ^ 2 / (1 + noiseV t ^ 2 * tailWeight S) := by positivity
  unfold u at hb
  rw [loss_identity h.drift h.hv hh] at hb
  linarith [sq_nonneg (qSlope S t (-vGain t * S.b 0 * noiseV t /
    (1 + noiseV t ^ 2 * tailWeight S)))]

theorem Matched.necessary (h : Matched S t) (hd : Dom (record S) (phase t)) :
    S.a 0 = shear t ∧ S.visible () := ⟨h.first_required hd,h.tail_required hd⟩

theorem Matched.no_reverse (h : Matched S t) (hv : S.visible ()) :
    ¬ Dom (phase t) (record S) := by
  intro hd
  obtain ⟨s,hs⟩ := h.phase_line 1
  have ac : phase t (line S 1 1) ≪ phase t (line S 1 0) := by
    rw [hs.relative 1 0]
    exact withDensity_absolutelyContinuous _ _
  have eq := (S.classification _ _ h.reg).1.mp (hd.ac _ _ ac) () hv
  have he : state (line S 1 0) = state (0,0) := by simp [line]
  rw [he,h.delta_line] at eq
  norm_num at eq

assert_kernel_only Matched.comparison
assert_kernel_only Matched.first_required
assert_kernel_only Matched.finite_limit
assert_kernel_only loss_identity
assert_kernel_only Matched.tail_required
assert_kernel_only Matched.necessary
assert_kernel_only Matched.no_reverse
end TetraStereo.Engine.RingSaddle.Missing
