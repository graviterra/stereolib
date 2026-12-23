import TetraStereo.Engine.RingRotorSplitBiasNewPScore

/-! # A uniform mean-square modulus independent of the clock -/
set_option autoImplicit false
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Vary
open Spectral
open Inverse (Pair infoAt info_pos)
open Launch (Bath stream)
variable (S : ℕ → Pair) (i : ℕ)

private theorem exp_gap {s t : ℝ} (h : s ≤ t) :
    2*(exp (-s/2)-exp (-t/2))^2 ≤
      (t-s)^2 * (exp (-s/2)^2+exp (-t/2)^2) := by
  have h₁ := exp_le_exp.mpr (show -t/2 ≤ -s/2 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (add_one_le_exp ((s-t)/2)) (exp_pos (-s/2)).le
  rw [← exp_add, show (s-t)/2 + -s/2 = -t/2 by ring] at h₂
  have he : 0 ≤ 2*(exp (-s/2)-exp (-t/2)) := by linarith
  have hu : 2*(exp (-s/2)-exp (-t/2)) ≤ (t-s) * exp (-s/2) := by linarith
  have hs := pow_le_pow_left₀ he hu 2
  linarith only [hs,sq_nonneg (exp (-s/2)-exp (-t/2)),sq_nonneg ((t-s)*exp (-t/2))]

private theorem slope_free {s t p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    2 - 2 * ((amplitude s * p^2 + amplitude t * q^2) / (amplitude s + amplitude t))
      / (p*q) ≤ (t-s)^2 := by
  have he : 2*(exp (-s/2)-exp (-t/2))^2 ≤
      (t-s)^2 * (exp (-s/2)^2+exp (-t/2)^2) := by
    rcases le_total s t with h | h
    · exact exp_gap h
    rw [sub_sq_comm, sub_sq_comm t s,add_comm]
    exact exp_gap h
  have ha (x : ℝ) : amplitude x = exp (-x/2)^2 := by
    rw [sq,← exp_add,show -x/2 + -x/2 = -x by ring]
    rfl
  rw [ha,ha]
  field_simp
  simp only [← neg_div]
  linarith only [mul_le_mul_of_nonneg_right he (mul_pos hp hq).le,
    sq_nonneg (exp (-s/2)*p-exp (-t/2)*q)]

theorem entire_bound (s t : ℝ) : (∫ ω, (entire S i t ω - entire S i s ω)^2 ∂stream) ≤
    (t-s)^2 := by
  have hs := info_pos S i _ (noise_pos s)
  have ht := info_pos S i _ (noise_pos t)
  have hh := slope_free (s := s) (t := t) (sqrt_pos.mpr hs) (sqrt_pos.mpr ht)
  rw [sq_sqrt hs.le,sq_sqrt ht.le] at hh
  rw [(entire_moments S i s t).2]
  exact hh

theorem entire_control : RegularPath.Control stream (entire S i) :=
  ⟨entire_meas S i,fun s t => (entire_moments S i s t).1,entire_bound S i⟩

local instance envelopeMeas : MeasurableSpace C(ℝ,ℝ) := borel _
local instance envelopeBorel : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

theorem fullPath_meas : Measurable (fullPath S i) := (entire_control S i).version_meas

theorem fullPath_eval (t : ℝ) : (fun ω => fullPath S i ω t) =ᵐ[stream] entire S i t :=
  (entire_control S i).version_eval t

assert_kernel_only entire_bound
assert_kernel_only fullPath_meas
assert_kernel_only fullPath_eval
end TetraStereo.Engine.RingSaddle.Vary
