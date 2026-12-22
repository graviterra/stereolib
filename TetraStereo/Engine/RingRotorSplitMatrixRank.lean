import TetraStereo.Engine.RingRotorSplitMatrixAxis

/-! # The limiting information bilinear form in the single surviving direction -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ι : Type*} [Fintype ι] (S : Model ι) {w : ℕ → ℝ} {c : ℝ}

def scaled (w : ℕ → ℝ) (x y : E ι) (N : ℕ) :=
  ⟪S.information N x,y⟫_ℝ / (∑ n ∈ range N, w n)

lemma scaled_diag (w : ℕ → ℝ) (x : E ι) (N : ℕ) :
    S.scaled w x x N =
    (∑ n ∈ range N, ‖S.T (n+1) x‖ ^ 2) / (∑ n ∈ range N, w n) := by
  simp only [scaled,information,LinearMap.sum_apply,sum_inner,LinearMap.comp_apply,
    LinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq,ContinuousLinearMap.coe_coe]

lemma cross (x y : E ι) (N : ℕ) :
    ⟪S.information N x,y⟫_ℝ = ∑ i ∈ panel ι N, ⟪S.row i,x⟫_ℝ * ⟪S.row i,y⟫_ℝ := by
  have he := Ridge.pairing S.row (panel ι N) x y
  rw [S.panel_normal,LinearMap.add_apply,LinearMap.id_apply,inner_add_left,Ridge.form] at he
  exact add_left_cancel he

lemma scaled_symm (w : ℕ → ℝ) (x y : E ι) (N : ℕ) :
    S.scaled w x y N = S.scaled w y x N := by
  rw [scaled,scaled,S.cross,S.cross]
  exact congrArg (· / _) (sum_congr rfl fun i _ => mul_comm _ _)

lemma cross_sq (w : ℕ → ℝ) (x y : E ι) (N : ℕ) :
    (S.scaled w x y N)^2 ≤ S.scaled w x x N * S.scaled w y y N := by
  unfold scaled
  rw [S.cross,S.cross,S.cross,div_pow,div_mul_div_comm,← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq (panel ι N)
    (fun i => ⟪S.row i,x⟫_ℝ) (fun i => ⟪S.row i,y⟫_ℝ)

lemma mixed_limit {x y : E ι}
    (hx : Tendsto (S.scaled w x x) atTop (𝓝 c))
    (hy : Tendsto (S.scaled w y y) atTop (𝓝 0)) :
    Tendsto (S.scaled w x y) atTop (𝓝 0) := by
  have hp := hx.mul hy
  rw [mul_zero] at hp
  have ht : Tendsto (fun n => (S.scaled w x y n)^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun n => sq_nonneg _) (S.cross_sq w x y)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_zero,Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using ht.sqrt

namespace Axis
variable {S} {a : E ι} {L : E ι →L[ℝ] ℝ} (H : S.Axis a L w c) (hd : ¬ Summable w)
include H hd

lemma main_limit : Tendsto (S.scaled w a a) atTop (𝓝 c) := by
  simp_rw [show S.scaled w a a = _ from funext (S.scaled_diag w a)]
  exact prefix_ratio H.pos hd H.main

lemma rem_limit {z : E ι} (hz : L z = 0) :
    Tendsto (S.scaled w z z) atTop (𝓝 0) := by
  rw [show S.scaled w z z = _ from funext (S.scaled_diag w z)]
  exact (H.rem z hz).hasSum.tendsto_sum_nat.div_atTop
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (H.pos n).le)).mp hd)

theorem rank_one (x y : E ι) :
    Tendsto (S.scaled w x y) atTop (𝓝 (c * L x * L y)) := by
  let rx := x - L x • a
  let ry := y - L y • a
  have hx := H.rem_limit hd (z := rx) (by simp [rx,H.unit])
  have hy := H.rem_limit hd (z := ry) (by simp [ry,H.unit])
  have hm := H.main_limit hd
  have ht := ((((hm.mul_const (L x)).mul_const (L y)).add
    ((S.mixed_limit hm hx).mul_const (L y))).add
    ((S.mixed_limit hm hy).mul_const (L x))).add (S.mixed_limit hx hy)
  simp only [zero_mul,add_zero] at ht
  refine ht.congr fun n => ?_
  rw [S.scaled_symm w a rx]
  simp only [rx,ry,scaled,map_sub,map_smul,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

assert_kernel_only rank_one
end Axis
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
