import TetraStereo.Engine.RingRotorSplitMatrixEigen

/-! # Sharp growth of the greatest eigenvalue from the rank-one limit -/
set_option autoImplicit false
noncomputable section
open Real Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn

variable {ρ q : ℝ} {δ : ℕ → ℝ}

variable {S : Model (Fin 2)} {w : ℕ → ℝ} {c : ℝ} {a : Plane} {L : Plane →L[ℝ] ℝ}
  (A : S.Axis a L w c)
include A

theorem bounded_info (hs : Summable w) : ∃ B, ∀ n, 0 ≤ topInfo S n ∧ topInfo S n ≤ B := by
  have hh (x : Plane) := (S.resolvent_limit.2 x).mp ((A.kernel x).mpr (.inl hs))
  obtain ⟨b,hb⟩ := hh hAxis
  obtain ⟨d,hd⟩ := hh vAxis
  exact ⟨b+d,fun n => ⟨top_nonneg S n,(top_le_trace S n).trans (add_le_add (hb n) (hd n))⟩⟩

theorem info_ratio (hd : ¬ Summable w) :
    ∃ B > 0, Tendsto (fun n => topInfo S n / series w n) atTop (𝓝 B) := by
  obtain ⟨v,hv,_,ht⟩ := rank_direction A hd
  have h₀ := norm_pos_iff.mpr hv
  have hc := A.constant
  refine ⟨c*‖v‖^2,by positivity,?_⟩
  have hl := (ht v v).div_const (‖v‖^2)
  rw [real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _ (pow_ne_zero _ h₀.ne')] at hl
  have hu := (ht hAxis hAxis).add (ht vAxis vAxis)
  rw [mul_assoc,mul_assoc c,← sq,← sq,← mul_add,coordinate_sum] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ?_) (fun n => ?_)
  · unfold scaled
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (rayleigh_le S n v hv) (sum_nonneg fun j _ => (A.pos j).le)
  · unfold scaled
    rw [← add_div]
    exact div_le_div_of_nonneg_right (top_le_trace S n) (sum_nonneg fun j _ => (A.pos j).le)

omit A in
def Growth (S : Model (Fin 2)) (p : ℝ) :=
  (p < 1 → ∃ C > 0, Tendsto (fun n : ℕ => topInfo S n / (n:ℝ)^(1-p)) atTop (𝓝 C)) ∧
  (p = 1 → ∃ C > 0, Tendsto (fun n : ℕ => topInfo S n / log n) atTop (𝓝 C)) ∧
  (1 < p → ∃ B, ∀ n, 0 ≤ topInfo S n ∧ topInfo S n ≤ B)

theorem info_growth {b p : ℝ} (hb : 0 < b)
    (hw : Tendsto (fun n : ℕ => w n/(n:ℝ)^(-p)) atTop (𝓝 b)) : Growth S p := by
  have hk := power_criterion hb hw
  have hs (hp : p ≤ 1) : ¬ Summable w := mt hk.mp (not_lt.mpr hp)
  have ht (n : ℕ) (hn : 0 < n) : 0 < series w n :=
    sum_pos (fun j _ => A.pos j) (nonempty_range_iff.mpr hn.ne')
  refine ⟨fun hp => ?_,fun hp => ?_,fun hp => bounded_info A (hk.mpr hp)⟩
  · obtain ⟨C,hC,h⟩ := info_ratio A (hs hp.le)
    have h₁ := sub_pos.mpr hp
    refine ⟨_,mul_pos hC (div_pos hb h₁),(h.mul (power_growth A.pos hb hw hp)).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn using div_mul_div_cancel₀ (ht n hn).ne'
  · subst p
    obtain ⟨C,hC,h⟩ := info_ratio A (hs le_rfl)
    refine ⟨_,mul_pos hC hb,(h.mul (logarithmic_growth A.pos hb hw)).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn using div_mul_div_cancel₀ (ht n hn).ne'

assert_kernel_only info_growth
assert_kernel_only info_ratio
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Turn
