import TetraStereo.Engine.RingRotorSplitMatrixLocal

/-! # Normalized product bounds without explicit singular values -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

variable (S : Model (Fin 2))

def relative (a x : Plane) (n : ℕ) := ‖S.P n x‖ / ‖S.P n a‖

namespace Planar
variable {S} (H : S.Planar ρ α σ axis) (ha : a ≠ 0)
include H ha

theorem slope_le (x : Plane) (n : ℕ) :
    |S.slope a n x| ≤ S.relative a x n := by
  have hp := H.nonzero n ha
  rw [slope,relative,abs_div,abs_of_pos (pow_pos hp 2)]
  refine (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)).trans_eq ?_
  field_simp

theorem transverse_le (x : Plane) (n : ℕ) :
    S.decay ρ a n * |wedge a x| ≤ S.relative a x n := by
  have hp := H.nonzero n ha
  have hh : |wedge (S.P n a) (S.P n x)| ≤ ‖S.P n a‖ * ‖S.P n x‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [sq_abs,mul_pow,← lagrange]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [H.area,abs_mul,abs_of_nonneg (pow_nonneg H.positive.le _)] at hh
  rw [decay,relative,div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq ?_
  field_simp

theorem relative_step (x : Plane) (n : ℕ) :
    S.relative a x (n+1) ≤ S.relative a x n + S.decay ρ a n * (|wedge a x| / ρ) := by
  have hp := H.nonzero n ha
  have hn := H.nonzero (n+1) ha
  have he : S.P (n+1) x =
      S.slope a n x • S.P (n+1) a + S.R (n+1) (S.residual a n x) := by
    rw [P,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,residual,map_sub,map_smul,add_sub_cancel]
  have ht : ‖S.P (n+1) x‖ ≤ |S.slope a n x| * ‖S.P (n+1) a‖ + ‖S.residual a n x‖ := by
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ (H.limits n _).2)
    rw [norm_smul,Real.norm_eq_abs]
  have hb : ρ*‖S.P n a‖ ≤ ‖S.P (n+1) a‖ := (H.limits n _).1
  refine (div_le_div_of_nonneg_right ht hn.le).trans ?_
  rw [add_div,mul_div_cancel_right₀ _ hn.ne']
  refine add_le_add (H.slope_le ha x n)
    ((div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos H.positive hp) hb).trans_eq ?_)
  have hρ := H.positive
  rw [decay]
  field_simp
  nlinarith [H.height ha n x]

theorem relative_sum (x : Plane) (j n : ℕ) :
    S.relative a x (j+n) ≤ S.relative a x j +
      (∑ k ∈ range n, S.decay ρ a (j+k)) * (|wedge a x| / ρ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,sum_range_succ,add_mul,← add_assoc]
    exact (H.relative_step ha x _).trans (add_le_add ih le_rfl)

variable (hs : S.Slow a)
include hs

theorem relative_bound :
    ∃ C > 0, ∀ j n : ℕ, j ≤ n → ∀ x, S.relative a x n ≤ C * S.relative a x j := by
  obtain ⟨B,hB,h⟩ := H.local_decay ha hs
  have hρ := H.positive
  refine ⟨1+B/ρ,by positivity,fun j n hn x => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine (H.relative_sum ha x j k).trans ?_
  rw [add_mul,one_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (h j k) (by positivity)).trans ?_)
  rw [show B * S.decay ρ a j * (|wedge a x| / ρ) =
    B/ρ * (S.decay ρ a j * |wedge a x|) by ring]
  exact mul_le_mul_of_nonneg_left (H.transverse_le ha x j) (by positivity)

assert_kernel_only relative_step
assert_kernel_only relative_bound
end Planar
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
