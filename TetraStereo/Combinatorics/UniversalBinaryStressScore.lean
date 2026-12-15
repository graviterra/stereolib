import TetraStereo.Combinatorics.UniversalBinaryStressCeiling

/-!
# Eliminate the three spatial shifts

With a strictly positive determinant, solve the equilibrium equations
and substitute in the penalized objective. Multiplication by the positive
determinant leaves a polynomial in the three multipliers and the original
Gram data. This step needs no division by an input length.
-/

namespace TetraStereo.Combinatorics.Universal.Binary.Stress
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def score (u v : V) (r a b c : ℝ) :=
  delta a b c * (a+b+c) * r^2 + b*(a+c)*‖u‖^2 + c*(a+b)*‖v‖^2 +
    (4*a-2)*b*c*⟪u,v⟫_ℝ

variable {u v i j k : V} {r a b c : ℝ}

theorem Balance.linear (m : Balance u v i j k a b c) (r : ℝ) :
    2 * penalized u v i j k r a b c =
      2 * (a+b+c) * r^2 + ⟪u,v+k-i⟫_ℝ + ⟪v,u+j-i⟫_ℝ := by
  have h := congrArg (fun w : V => ⟪w,i⟫_ℝ) m.center
  have s := congrArg (fun w : V => ⟪w,j⟫_ℝ) m.first
  have t := congrArg (fun w : V => ⟪w,k⟫_ℝ) m.second
  simp only [penalized,bend,real_inner_smul_left,inner_neg_left,inner_add_left,inner_sub_left,
    inner_add_right,inner_sub_right,real_inner_self_eq_norm_sq] at h s t ⊢
  linarith only [h,s,t,real_inner_comm u v,real_inner_comm v i,real_inner_comm v j,
    real_inner_comm i j,real_inner_comm i k,real_inner_comm j k]

private theorem scale (hd : 0 < delta a b c) (x : V) : ∃ y, delta a b c • y = x :=
  ⟨(delta a b c)⁻¹ • x,by rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]⟩

private theorem cancel (hd : 0 < delta a b c) {x y : V}
    (eq : delta a b c • x = delta a b c • y) : x = y := by
  rw [← sub_eq_zero,← smul_sub] at eq
  exact sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left hd.ne')

theorem canonical (u v : V) (r : ℝ) (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 < delta a b c) :
    ∃ i j k, Balance u v i j k a b c ∧
      delta a b c * penalized u v i j k r a b c = score u v r a b c := by
  obtain ⟨i,hi⟩ := scale hd (-(b*(2*c+1)) • u - (c*(2*b+1)) • v)
  obtain ⟨j,hj⟩ := scale hd ((a+c) • u + (c*(2*a-1)) • v)
  obtain ⟨k,hk⟩ := scale hd ((b*(2*a-1)) • u + (a+b) • v)
  have U : delta a b c • (u+j-i) = ((4*a-2)*b*c) • u + (2*c*(a+b)) • v := by
    rw [smul_sub,smul_add,hi,hj]
    unfold delta
    module
  have W : delta a b c • (v+k-i) = (2*b*(a+c)) • u + ((4*a-2)*b*c) • v := by
    rw [smul_sub,smul_add,hi,hk]
    unfold delta
    module
  have m : Balance u v i j k a b c := by
    refine ⟨ha,hb,hc,cancel hd ?_,cancel hd ?_,cancel hd ?_⟩
    · rw [smul_neg,smul_add,U,W,smul_comm (delta a b c) (2*a),hi]
      module
    · rw [W,smul_comm (delta a b c) (2*b),hj]
      module
    · rw [U,smul_comm (delta a b c) (2*c),hk]
      module
  refine ⟨i,j,k,m,?_⟩
  have s := congrArg (fun x : V => ⟪u,x⟫_ℝ) W
  have t := congrArg (fun x : V => ⟪v,x⟫_ℝ) U
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at s t
  rw [real_inner_comm u v] at t
  have e := m.linear r
  unfold score
  linear_combination (delta a b c/2)*e + (1/2)*s + (1/2)*t

assert_kernel_only Balance.linear
assert_kernel_only canonical
end
end TetraStereo.Combinatorics.Universal.Binary.Stress
