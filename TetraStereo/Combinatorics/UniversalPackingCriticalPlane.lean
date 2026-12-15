import TetraStereo.Combinatorics.UniversalPackingCriticalGram

/-!
# Plane equations from spatial contacts

All transverse projections lie in one plane. If two distinct sites
have the same projection onto every displacement of the opposite triple,
the difference of these sites supplies a second normal.
-/
namespace TetraStereo.Combinatorics.Universal.Packing.Critical
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {d n r u v z : V}

private theorem normal (hd : d ≠ 0) (dr : ⟪d,r⟫_ℝ = 0)
    (du : ⟪d,u⟫_ℝ = 0) (dv : ⟪d,v⟫_ℝ = 0) : det r u v = 0 := by
  by_contra pos
  have test (x y : V) : det d x y = 0 := by
    apply (mul_eq_zero.mp (show det r u v * det d x y = 0 from ?_)).resolve_left pos
    rw [HexagonOrbit.mixed_gram,real_inner_comm d r,real_inner_comm d u,
      real_inner_comm d v,dr,du,dv]
    ring
  apply hd
  ext k
  fin_cases k
  · simpa [det] using test !₂[0,1,0] !₂[0,0,1]
  · simpa [det] using test !₂[0,0,1] !₂[1,0,0]
  · simpa [det] using test !₂[1,0,0] !₂[0,1,0]

theorem planar (hd : d ≠ 0) (dr : ⟪d,r⟫_ℝ = 0) (du : ⟪d,u⟫_ℝ = 0)
    (dz : ⟪d,z⟫_ℝ = 0) :
    gram ⟪r,r⟫_ℝ ⟪u,u⟫_ℝ ⟪z,z⟫_ℝ ⟪r,u⟫_ℝ ⟪r,z⟫_ℝ ⟪u,z⟫_ℝ = 0 := by
  have h := HexagonOrbit.mixed_gram r u z r u z
  rw [normal hd dr du dz,real_inner_comm r u,real_inner_comm r z,real_inner_comm u z] at h
  unfold gram
  linarith only [h]

theorem transverse_side (hd : d ≠ 0) (hn : n ≠ 0)
    (nd : ⟪n,d⟫_ℝ = 0) (nu : ⟪n,u⟫_ℝ = 0) (nv : ⟪n,v⟫_ℝ = 0)
    (dr : ⟪d,r⟫_ℝ = 0) (du : ⟪d,u⟫_ℝ = 0) (dv : ⟪d,v⟫_ℝ = 0) :
    ⟪v,v⟫_ℝ * ⟪r,u⟫_ℝ^2 - ⟪r,v⟫_ℝ^2 * ⟪u,u⟫_ℝ = 0 := by
  have h := normal hn nd nu nv
  have a := HexagonOrbit.mixed_gram d u v d u r
  have b := HexagonOrbit.mixed_gram d u v d v r
  rw [h,dr,du,real_inner_comm r u,real_inner_comm r v,real_inner_comm u v] at a
  rw [h,dr,dv,real_inner_comm r u,real_inner_comm r v] at b
  apply mul_left_cancel₀ (show ⟪d,d⟫_ℝ ≠ 0 by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hd))
  linear_combination ⟪r,v⟫_ℝ*a + ⟪r,u⟫_ℝ*b

def transverse (d x : V) : V := x - (⟪d,x⟫_ℝ/⟪d,d⟫_ℝ) • d

theorem transverse_ortho (hd : d ≠ 0) (x : V) : ⟪d,transverse d x⟫_ℝ = 0 := by
  have h : ⟪d,d⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hd)
  rw [transverse,inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ h,sub_self]

theorem transverse_dot (hd : d ≠ 0) (x y : V) :
    ⟪transverse d x,transverse d y⟫_ℝ = ⟪x,y⟫_ℝ - ⟪d,x⟫_ℝ*⟪d,y⟫_ℝ/⟪d,d⟫_ℝ := by
  rw [show transverse d x = x - (⟪d,x⟫_ℝ/⟪d,d⟫_ℝ) • d by rfl,
    inner_sub_left,real_inner_smul_left,transverse_ortho hd,mul_zero,sub_zero,
    transverse,inner_sub_right,real_inner_smul_right,real_inner_comm d x]
  ring

theorem transverse_preserve (nd : ⟪n,d⟫_ℝ = 0) (nx : ⟪n,r⟫_ℝ = 0) :
    ⟪n,transverse d r⟫_ℝ = 0 := by
  rw [transverse,inner_sub_right,real_inner_smul_right,nd,nx,mul_zero,sub_zero]

assert_kernel_only planar
assert_kernel_only transverse_side
assert_kernel_only transverse_ortho
assert_kernel_only transverse_dot
assert_kernel_only transverse_preserve
end
end TetraStereo.Combinatorics.Universal.Packing.Critical
