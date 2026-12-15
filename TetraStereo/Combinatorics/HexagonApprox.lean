import TetraStereo.Combinatorics.HexagonNormal

/-!
# Turning estimates from perturbed local tetrahedra

The only inputs per internal site are three bond squares and three pair
products. The unnormalized normal is used in both directions along the rail.
-/
namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section
open scoped InnerProductSpace

structure Near (u v g : V) (δ : ℝ) : Prop where
  u₂ : |‖u‖^2 - 1| ≤ δ^2
  v₂ : |‖v‖^2 - 1| ≤ δ^2
  g₂ : |‖g‖^2 - 1| ≤ δ^2
  uv : |⟪u,v⟫_ℝ - 1/3| ≤ δ^2
  ug : |⟪u,g⟫_ℝ + 1/3| ≤ δ^2
  vg : |⟪v,g⟫_ℝ - 1/3| ≤ δ^2

def axis (u v g : V) := g - (1/2:ℝ) • (v-u)

variable {δ : ℝ} {u v g w f : V}

private theorem small_normal (hd : 0 ≤ δ) (ht : δ ≤ 1/1000)
    (hf : |‖f‖^2 - 8/9| ≤ 2*δ^2) (hw : |‖w‖^2 - 2/3| ≤ 4*δ^2)
    (hu : |‖u‖^2 - 1| ≤ δ^2)
    (hwu : |⟪w,u⟫_ℝ| ≤ 2*δ^2)
    (hfu : |⟪f,u⟫_ℝ| ≤ 2*δ^2)
    (hfw : |⟪f,w⟫_ℝ| ≤ 3*δ^2) :
    ‖f - sense (decide (0 < ⟪f,cp w u⟫_ℝ)) • cp w u‖ ≤ δ/10 := by
  have hh : δ^2 ≤ (1/1000:ℝ)^2 := pow_le_pow_left₀ hd ht 2
  obtain ⟨w₁,w₂⟩ := abs_le.mp hw
  obtain ⟨u₁,u₂⟩ := abs_le.mp hu
  apply normal_approx hd ht hf
  · have a := pow_le_pow_left₀ (abs_nonneg _) hwu 2
    rw [sq_abs] at a
    have b := mul_le_mul_of_nonneg_right u₂ (sq_nonneg ‖w‖)
    have c := mul_le_mul_of_nonneg_right u₁ (sq_nonneg ‖w‖)
    have d := mul_le_mul_of_nonneg_right w₂ (sq_nonneg δ)
    have e := mul_le_mul_of_nonneg_right hh (sq_nonneg δ)
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d,e,w₁,w₂,cp_norm w u,sq_nonneg δ,sq_nonneg ⟪w,u⟫_ℝ]
  · rw [triple_cp]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have wu : ‖w‖ ≤ 1 := by nlinarith only [hh,w₂]
    have uu : ‖u‖ ≤ 2 := by nlinarith only [hh,u₂]
    have h₁ := mul_le_mul hfu wu (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul hfw uu (norm_nonneg _) (by positivity)
    linarith only [h₁,h₂]

private theorem axis_bounds (h : Near u v g δ) :
    |‖axis u v g‖^2 - 2/3| ≤ 4*δ^2 ∧
    |⟪axis u v g,u⟫_ℝ| ≤ 2*δ^2 ∧ |⟪axis u v g,v⟫_ℝ| ≤ 2*δ^2 := by
  obtain ⟨a,b⟩ := abs_le.mp h.u₂
  obtain ⟨c,d⟩ := abs_le.mp h.v₂
  obtain ⟨e,f⟩ := abs_le.mp h.g₂
  obtain ⟨i,j⟩ := abs_le.mp h.uv
  obtain ⟨k,l⟩ := abs_le.mp h.ug
  obtain ⟨m,n⟩ := abs_le.mp h.vg
  simp only [axis, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm u v,
    real_inner_comm u g, real_inner_comm v g, abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem Near.forward (h : Near u v g δ) (hd : 0 ≤ δ) (ht : δ ≤ 1/1000) :
    ‖v - (1/3:ℝ) • u - sense (decide (0 < det u v g)) • cp (axis u v g) u‖ ≤ δ/10 := by
  obtain ⟨hw,hu,hv⟩ := axis_bounds h
  rw [← forward_det, ← show axis u v g = g - (1/2:ℝ) • (v-u) from rfl]
  refine small_normal hd ht ?_ hw h.u₂ hu ?_ ?_
  all_goals
    obtain ⟨a,b⟩ := abs_le.mp h.u₂
    obtain ⟨c,d⟩ := abs_le.mp h.v₂
    obtain ⟨e,f⟩ := abs_le.mp h.uv
    obtain ⟨i,j⟩ := abs_le.mp hu
    obtain ⟨m,n⟩ := abs_le.mp hv
    simp only [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, inner_sub_left, real_inner_comm u v,
      real_inner_comm (axis u v g) v, real_inner_comm (axis u v g) u,
      real_inner_self_eq_norm_sq, abs_le]
    constructor <;> linarith

theorem Near.backward (h : Near u v g δ) (hd : 0 ≤ δ) (ht : δ ≤ 1/1000) :
    ‖(1/3:ℝ) • v - u - sense (decide (0 < det u v g)) • cp (axis u v g) v‖ ≤ δ/10 := by
  obtain ⟨hw,hu,hv⟩ := axis_bounds h
  rw [← backward_det, ← show axis u v g = g - (1/2:ℝ) • (v-u) from rfl]
  refine small_normal hd ht ?_ hw h.v₂ hv ?_ ?_
  all_goals
    obtain ⟨a,b⟩ := abs_le.mp h.u₂
    obtain ⟨c,d⟩ := abs_le.mp h.v₂
    obtain ⟨e,f⟩ := abs_le.mp h.uv
    obtain ⟨i,j⟩ := abs_le.mp hu
    obtain ⟨m,n⟩ := abs_le.mp hv
    simp only [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left,
      RCLike.conj_to_real, inner_sub_left, real_inner_comm u v,
      real_inner_comm (axis u v g) v, real_inner_comm (axis u v g) u,
      real_inner_self_eq_norm_sq, abs_le]
    constructor <;> linarith

assert_kernel_only Near.forward
assert_kernel_only Near.backward

end

end TetraStereo.Combinatorics.HexagonStrip
