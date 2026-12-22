import TetraStereo.Engine.RingRotorSplitMatrixFull
import TetraStereo.Engine.RingRotorSplitMatrixOutput

/-! # Recoverable phases for the actual pivot sequence -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

namespace Joint
variable {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L)
include J


open Real Power
variable {p c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun n : ℕ => ‖S.P n a‖^2 / (n:ℝ)^(-p)) atTop (𝓝 c))
include hc ht

theorem signal_size : Power.Size (fun n => |signal S a (n-1)|) (p/2) := by
  have hT : Tendsto (fun n : ℕ => ‖S.P n a‖ * (n:ℝ)^(p/2)) atTop (𝓝 (√c)) :=
    (tendsto_add_atTop_iff_nat 1).mp (mesh_scale ht)
  have hr := Real.sqrt_pos.mpr hc
  have h : Power.Size (fun n => ‖S.P n a‖) (p/2) := by
    refine ⟨√c/2,2*√c,by positivity,by positivity,?_⟩
    filter_upwards [eventually_gt_atTop 0,hT.eventually (le_mem_nhds (show √c/2 < √c by linarith)),hT.eventually (ge_mem_nhds (show √c < 2*√c by linarith))] with n hn hl hu
    have hp : 0 < (n:ℝ)^(p/2) := by positivity
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, ← div_eq_mul_inv,div_le_iff₀ hp,le_div_iff₀ hp]
    exact ⟨hl,hu⟩
  have hα := H.friction
  have hσ := H.amplitude
  have hρ := H.positive
  refine h.transfer (c:=α/(2*σ)) (C:=((1+α)/σ/ρ)) (by positivity) (by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [Nat.sub_add_cancel hn] using (J.size (n-1)).2

theorem cusp_phase (P : Robust.Cusp) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    (hp : (∃ q, Power.Size s q ∧ p ≤ min (2/P.κ) (1+(2-P.κ)*q)) ∨
      ((∀ n, s n = 0) ∧ p ≤ 2/P.κ)) :
    ¬ Summable (fun n => cost P.κ (s (n+1)) (signal S a n)) := by
  have ht' := J.signal_size hc ht
  have hdiv : Diverges (fun n => cost P.κ (s n) (signal S a (n-1))) := by
    rcases hp with ⟨q,hq,h⟩ | ⟨hz,h⟩
    · exact (joint_phase P.small P.large.le ht' hq hs).mpr h
    · simp only [hz]
      exact (joint_unsmoothed_phase P.small P.large.le ht').mpr h
  have hn := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => cost_nonneg (hs n) P.κ (signal S a (n-1)))).mpr hdiv
  rw [← summable_nat_add_iff 1] at hn
  simpa using hn

assert_kernel_only signal_size
assert_kernel_only cusp_phase
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
