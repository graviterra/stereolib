import TetraStereo.Combinatorics.UniversalChoiceDimension

/-!
# Four evenly spaced points of a circle

D,A,B,C advance by the recurrence B = kA − D and C = kB − A.
R is the squared radius and T is twice the dot between successive
points. The recurrence uses k = T/R.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Dimension.Sharp

open scoped InnerProductSpace

abbrev Point := Space 3

noncomputable def advance (k : ℝ) (x y : Point) := k • y - x

structure Arc (R T : ℝ) (z x y : Point) : Prop where
  left : ‖x‖^2 = R
  right : ‖y‖^2 = R
  first : ⟪z,x⟫_ℝ = 0
  second : ⟪z,y⟫_ℝ = 0
  dot : ⟪x,y⟫_ℝ = T / 2

variable {R T k : ℝ} {z x y : Point}

theorem Arc.step (a : Arc R T z x y) (h : k * R = T) :
    Arc R T z y (advance k x y) := by
  refine ⟨a.right,?_,a.second,?_,?_⟩
  · rw [advance,norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      real_inner_smul_left,real_inner_comm x y,a.dot,a.left,a.right]
    linarith only [congrArg (fun t : ℝ => k * t) h]
  · rw [advance,inner_sub_right,real_inner_smul_right,a.first,a.second]; ring
  rw [advance,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm x y,a.dot,a.right]
  linarith only [h]

theorem Arc.skip (a : Arc R T z x y) (hr : 1 ≤ R) (ht : T ≤ 1)
    (h₀ : 0 ≤ k) (h₁ : k ≤ 1) : x ≠ advance k x y := by
  intro e
  have bad := congrArg (fun u : Point => ⟪x,u⟫_ℝ) e
  change ⟪x,x⟫_ℝ = ⟪x,advance k x y⟫_ℝ at bad
  rw [real_inner_self_eq_norm_sq,a.left,advance,inner_sub_right,real_inner_smul_right,
    a.dot,real_inner_self_eq_norm_sq,a.left] at bad
  linarith only [bad,mul_le_mul_of_nonneg_left ht h₀,h₁,hr]

theorem Arc.third (a : Arc R T z x y) (h : k * R = T) :
    ⟪advance k y (advance k x y),x⟫_ℝ = (T*k^2 - 3*T)/2 := by
  rw [advance,inner_sub_left,real_inner_smul_left,advance,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_comm x y,a.dot,a.left]
  linarith only [h]

noncomputable def pole : Point := !₂[1,0,0]
noncomputable def start (R : ℝ) : Point := !₂[0,Real.sqrt R,0]
noncomputable def offset (R k : ℝ) := k / 2 * Real.sqrt R
noncomputable def turn (R k : ℝ) : Point :=
  !₂[0,offset R k,Real.sqrt (R - (offset R k)^2)]

theorem pole_sq : ‖pole‖^2 = 1 := by
  norm_num [pole,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs]

theorem arc (hr : 0 ≤ R) (h₀ : 0 ≤ k) (h₁ : k ≤ 1) (h : k * R = T) :
    Arc R T pole (start R) (turn R k) := by
  have e := Real.sq_sqrt hr
  have t : (k / 2)^2 ≤ 1 := by nlinarith
  have pos : 0 ≤ R - (offset R k)^2 := by
    rw [offset,mul_pow,e]
    linarith only [mul_le_mul_of_nonneg_right t hr]
  constructor
  · norm_num [start,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,e]
  · norm_num [turn,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt pos]
  · norm_num [pole,start,PiLp.inner_apply,Fin.sum_univ_succ]
  · norm_num [pole,turn,PiLp.inner_apply,Fin.sum_univ_succ]
  norm_num [start,turn,PiLp.inner_apply,Fin.sum_univ_succ,offset]
  linarith only [congrArg (fun r : ℝ => k * r) e,h]

assert_kernel_only Arc.step
assert_kernel_only Arc.skip
assert_kernel_only Arc.third
assert_kernel_only arc

end TetraStereo.Combinatorics.Universal.Choice.Dimension.Sharp
