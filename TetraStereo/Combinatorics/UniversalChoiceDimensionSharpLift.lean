import TetraStereo.Combinatorics.UniversalChoiceDimensionSharpCircle

/-!
# Alternating axial offsets improve the first-order constant

The planar rim has squared radius 1 + ε − ε²/4. Alternating heights
±ε/2 restore its squared radii to 1 + ε and preserve the requested
successive contacts. The pole has squared length 1 − ε.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Dimension.Sharp

open scoped InnerProductSpace

noncomputable def radius (ε : ℝ) := 1 + ε - ε^2/4
noncomputable def twiceDot (ε : ℝ) := 3*ε + ε^2/2
noncomputable def factor (ε : ℝ) := twiceDot ε / radius ε
noncomputable def axis (ε : ℝ) : Point := Real.sqrt (1-ε) • pole
noncomputable def put (x : Point) (t : ℝ) := x + t • pole

variable {ε : ℝ} {x y : Point}

theorem factor_spec (h : 0 ≤ ε) (s : ε ≤ 1/100) :
    1 ≤ radius ε ∧ twiceDot ε ≤ 1 ∧ 0 ≤ factor ε ∧ factor ε ≤ 1 ∧
    factor ε * radius ε = twiceDot ε ∧ twiceDot ε * (factor ε)^2 ≤ ε^2 := by
  have hr : 1 ≤ radius ε := by unfold radius; nlinarith
  have pos : 0 < radius ε := by linarith
  have ht : twiceDot ε ≤ 4*ε := by unfold twiceDot; nlinarith
  have ht' : 0 ≤ twiceDot ε := by unfold twiceDot; positivity
  have t : 0 ≤ factor ε := div_nonneg ht' pos.le
  have k : factor ε ≤ 4*ε := (div_le_self ht' hr).trans ht
  refine ⟨hr,by linarith,t,by linarith,div_mul_cancel₀ _ pos.ne',?_⟩
  have hk : (factor ε)^2 ≤ 16 * ε^2 := by nlinarith only [h,t,k]
  calc
    _ ≤ 4*ε*(16*ε^2) := mul_le_mul ht hk (sq_nonneg _) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right s (sq_nonneg ε),sq_nonneg ε]

theorem factor_formula (ε : ℝ) :
    twiceDot ε * (factor ε)^2 = (3*ε + ε^2/2)^3 / (1+ε-ε^2/4)^2 := by
  rw [factor,div_pow,← mul_div_assoc,twiceDot,radius]
  ring

theorem axis_sq (s : ε ≤ 1/100) : ‖axis ε‖^2 = 1-ε := by
  rw [axis,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by linarith),pole_sq,
    mul_one]

theorem put_sq (n : ‖x‖^2 = radius ε) (p : ⟪pole,x⟫_ℝ = 0)
    {t : ℝ} (ht : t^2 = ε^2/4) : ‖put x t‖^2 = 1 + ε := by
  rw [put,norm_add_sq_real,real_inner_smul_right,real_inner_comm pole x,p,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,pole_sq,n,ht,radius]
  ring

theorem axis_test (h : 0 ≤ ε) (s : ε ≤ 1/100) (n : ‖x‖^2 = radius ε)
    (p : ⟪pole,x⟫_ℝ = 0) {t : ℝ} (ht : t = ε/2 ∨ t = -ε/2) :
    TwoSq ε (axis ε) (put x t) := by
  have hv : t^2 = ε^2/4 := by rcases ht with rfl|rfl <;> ring
  have d : ⟪axis ε,put x t⟫_ℝ = Real.sqrt (1-ε) * t := by
    rw [axis,put,real_inner_smul_left,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,pole_sq,p]; ring
  have b : Real.sqrt (1-ε) ≤ 1 := by
    nlinarith only [Real.sq_sqrt (by linarith : 0 ≤ 1-ε),h]
  rw [TwoSq,norm_sub_sq_real,axis_sq s,put_sq n p hv,d,abs_le]
  rcases ht with rfl|rfl <;> constructor <;>
    linarith only [mul_le_mul_of_nonneg_right b h,mul_nonneg (Real.sqrt_nonneg (1-ε)) h,h]

theorem chord (nx : ‖x‖^2 = radius ε) (ny : ‖y‖^2 = radius ε)
    (px : ⟪pole,x⟫_ℝ = 0) (py : ⟪pole,y⟫_ℝ = 0) :
    ‖put x (-ε/2) - put y (ε/2)‖^2 = 2*radius ε - 2*⟪x,y⟫_ℝ + ε^2 := by
  have e : put x (-ε/2) - put y (ε/2) = (x-y) - ε • pole := by unfold put; module
  rw [e,norm_sub_sq_real,norm_sub_sq_real,nx,ny,real_inner_smul_right,
    real_inner_comm pole (x-y),inner_sub_right,px,py,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,pole_sq]
  ring

theorem Arc.contact (a : Arc (radius ε) (twiceDot ε) pole x y) :
    ‖put x (-ε/2) - put y (ε/2)‖^2 = 2-ε := by
  rw [chord a.left a.right a.first a.second,a.dot,radius,twiceDot]
  ring

theorem Arc.reverse (a : Arc (radius ε) (twiceDot ε) pole x y) :
    Arc (radius ε) (twiceDot ε) pole y x :=
  ⟨a.right,a.left,a.second,a.first,by rw [real_inner_comm]; exact a.dot⟩

assert_kernel_only factor_spec
assert_kernel_only factor_formula
assert_kernel_only axis_test
assert_kernel_only chord
assert_kernel_only Arc.contact

end TetraStereo.Combinatorics.Universal.Choice.Dimension.Sharp
