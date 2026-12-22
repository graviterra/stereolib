import TetraStereo.Engine.RingRotorSplitMatrixRate

/-! # The observable line for planar splits with a slow reference vector -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

variable {S : Model (Fin 2)} {w : ℕ → ℝ} {c : ℝ}

namespace Planar
variable (H : S.Planar ρ α σ axis) (ha : a ≠ 0) (hs : S.Slow a)
include H ha hs

theorem fast {x : Plane} (hx : Tendsto (fun n => S.slope a n x) atTop (𝓝 0))
    {r : ℝ} (hr : ρ < r) (hr' : r < 1) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ n, ‖S.P n x‖ ≤ b * r^n := by
  obtain ⟨C,hC,h⟩ := H.geometric ha hs hr
  obtain ⟨B,hB,hb⟩ := H.drift_bound ha hs x hr
  have hp := H.positive.trans hr
  have hq : 0 < 1-r := sub_pos.mpr hr'
  refine ⟨C*(‖a‖ * |wedge a x|)+B/(1-r)*‖a‖, by positivity,fun n => ?_⟩
  have hd := dist_le_of_le_geometric_of_tendsto r B hr' hb hx n
  rw [dist_zero_right] at hd
  have he : S.P n x = S.residual a n x + S.slope a n x • S.P n a :=
    (sub_add_cancel _ _).symm
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have ht := mul_le_mul hd (H.nonexpansive n a) (norm_nonneg _) (by positivity)
  have hv := (H.residual_bound ha n x).trans (mul_le_mul_of_nonneg_right
    (h n) (by positivity))
  exact (add_le_add hv ht).trans_eq (by ring)

theorem finite_remainder {x : Plane} (hx : Tendsto (fun n => S.slope a n x) atTop (𝓝 0)) :
    Summable (fun n => ‖S.T (n+1) x‖^2) := by
  obtain ⟨r,hr,hr'⟩ := exists_between H.contract
  obtain ⟨b,_,hb⟩ := H.fast ha hs hx hr hr'
  have hr₀ := H.positive.trans hr
  have hα := H.friction
  have hσ := H.amplitude
  have hh := (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith : r^2 < 1)).mul_left
    (((1+α)/σ*b)^2)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hh
  have he := (H.exposure_bound n x).trans
      (mul_le_mul_of_nonneg_left (hb n) (by positivity))
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq ?_
  rw [← mul_assoc,mul_pow,← pow_mul,← pow_mul,mul_comm n 2]

theorem exposure_limit
    (hm : Tendsto (fun n => ‖S.P n a‖^2 / w n) atTop (𝓝 c)) :
    Tendsto (fun n => ‖S.T (n+1) a‖^2 / w n) atTop (𝓝 (c*(1+α)^2/σ^2)) := by
  have hσ := H.amplitude
  have hρ := H.positive
  have hp : 0 < 1+ρ := by positivity
  unfold Slow at hs
  have ht : Tendsto (fun n => ‖S.P (n+1) a‖^2 / w n) atTop (𝓝 c) := by
    have h := hm.div hs one_ne_zero
    rw [div_one] at h
    refine h.congr fun n => ?_
    have he := H.nonzero n ha
    rw [Pi.div_apply,div_div_div_comm,div_self (pow_ne_zero 2 he.ne'),one_div,inv_div]
  have hu := (((hm.const_mul (α^2*(1+ρ)+2*α*ρ)).add
    (ht.const_mul (1+ρ+2*α))).div_const (σ^2*(1+ρ)))
  convert hu.congr (f₂ := fun n => ‖S.T (n+1) a‖^2 / w n) (fun n => ?_) using 2
  · field_simp
    ring
  · rw [← mul_div_assoc,← mul_div_assoc,← add_div,← H.exposure_energy]
    field_simp

theorem single_axis (hw : ∀ n, 0 < w n) (hc : 0 < c)
    (hm : Tendsto (fun n => ‖S.P n a‖^2 / w n) atTop (𝓝 c)) :
    ∃ L : Plane →L[ℝ] ℝ, S.Axis a L w (c*(1+α)^2/σ^2) := by
  obtain ⟨L,hl,h⟩ := H.functional ha hs
  have hσ := H.amplitude
  have hα := H.friction
  exact ⟨L,hl,hw,by positivity,H.exposure_limit ha hs hm,fun z hz =>
    H.finite_remainder ha hs (by simpa only [hz] using h z)⟩

assert_kernel_only fast
assert_kernel_only exposure_limit
assert_kernel_only single_axis
end Planar
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
