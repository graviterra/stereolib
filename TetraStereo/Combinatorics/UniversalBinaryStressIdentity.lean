import TetraStereo.Combinatorics.UniversalBinaryStressBalance

/-!
# Exact second variation and the three-scalar quadratic

After subtracting three multiples of squared displacement lengths,
the linear terms cancel at a balanced triple. The quadratic remainder
is a copy of the same scalar form on each Cartesian axis.
-/

namespace TetraStereo.Combinatorics.Universal.Binary.Stress
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def quad (a b c x y z : ℝ) := (y-x)*(z-x) - a*x^2 - b*y^2 - c*z^2

def PSD (a b c : ℝ) := ∀ x y z : ℝ, quad a b c x y z ≤ 0

def remainder (a b c : ℝ) (x y z : V) :=
  ⟪y-x,z-x⟫_ℝ - a*‖x‖^2 - b*‖y‖^2 - c*‖z‖^2

variable {u v i j k x y z : V} {a b c r : ℝ}

theorem remainder_smul (a b c s : ℝ) (x y z : V) :
    remainder a b c (s • x) (s • y) (s • z) = s^2 * remainder a b c x y z := by
  simp only [remainder,← smul_sub,real_inner_smul_left,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem remainder_axis (a b c x y z : ℝ) (n : V) :
    remainder a b c (x • n) (y • n) (z • n) = ‖n‖^2 * quad a b c x y z := by
  simp only [remainder,quad,← sub_smul,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem PSD.bound (h : PSD a b c) (x y z : V) : remainder a b c x y z ≤ 0 := by
  have g : remainder a b c x y z = ∑ l : Fin 3, quad a b c (x l) (y l) (z l) := by
    simp only [remainder,← real_inner_self_eq_norm_sq,PiLp.inner_apply,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [quad]
    ring
  rw [g]
  exact Finset.sum_nonpos (fun l _ => h _ _ _)

private theorem linear_term (u v x y z : V) :
    ⟪u+(y-x),v+(z-x)⟫_ℝ =
    ⟪u,v⟫_ℝ + ⟪-(u+v),x⟫_ℝ + ⟪v,y⟫_ℝ + ⟪u,z⟫_ℝ + ⟪y-x,z-x⟫_ℝ := by
  rw [inner_add_left,inner_add_right,inner_add_right,inner_sub_right,inner_sub_left,
    inner_neg_left,inner_add_left]
  linarith only [real_inner_comm v y,real_inner_comm v x]

theorem Balance.identity (m : Balance u v i j k a b c) (x y z : V) :
    bend u v (i+x) (j+y) (k+z) = bend u v i j k +
      a*(‖i+x‖^2 - ‖i‖^2) + b*(‖j+y‖^2 - ‖j‖^2) + c*(‖k+z‖^2 - ‖k‖^2) +
      remainder a b c x y z := by
  have t := linear_term (u+j-i) (v+k-i) x y z
  have a1 := congrArg (fun w : V => ⟪w,x⟫_ℝ) m.center
  have a2 := congrArg (fun w : V => ⟪w,y⟫_ℝ) m.first
  have a3 := congrArg (fun w : V => ⟪w,z⟫_ℝ) m.second
  simp only [real_inner_smul_left] at a1 a2 a3
  unfold bend remainder
  rw [show u+(j+y)-(i+x) = (u+j-i)+(y-x) by abel,
      show v+(k+z)-(i+x) = (v+k-i)+(z-x) by abel,
      norm_add_sq_real,norm_add_sq_real,norm_add_sq_real]
  linarith only [t,a1,a2,a3]

theorem Peak.on_sphere (p : Peak u v r i j k) (m : Balance u v i j k a b c)
    (hi : ‖i+x‖ = r) (hj : ‖j+y‖ = r) (hk : ‖k+z‖ = r) :
    remainder a b c x y z ≤ 0 := by
  have h := p.top _ _ _ hi hj hk
  rw [m.identity,hi,hj,hk,p.center,p.first,p.second] at h
  linarith only [h]

assert_kernel_only remainder_smul
assert_kernel_only remainder_axis
assert_kernel_only PSD.bound
assert_kernel_only Balance.identity
assert_kernel_only Peak.on_sphere

end
end TetraStereo.Combinatorics.Universal.Binary.Stress
