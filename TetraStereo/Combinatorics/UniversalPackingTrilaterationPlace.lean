import TetraStereo.Combinatorics.UniversalPackingTrilaterationFrame

/-!
# Trilateration by normalizing the trial normal

All three input readings are squared lengths. The construction is total.
Its geometric contract uses a nonzero plane normal, a trial point off the
plane and nonnegative squared height above the plane.
-/

namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

namespace Tri

def place (r s t : ℝ) (f u v : V) : V :=
  foot r s t u v +
    Real.sqrt ((r - ‖foot r s t u v‖^2) / ‖offset f u v‖^2) • offset f u v

variable {r s t : ℝ} {f u v : V}

theorem fixed (hr : ‖f‖^2 = r) (hs : ‖f-u‖^2 = s) (ht : ‖f-v‖^2 = t)
    (reg : det f u v ≠ 0) : place r s t f u v = f := by
  obtain ⟨nz,no⟩ := regular reg
  rw [place,height_at hr hs ht nz,div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr no)),
    Real.sqrt_one,one_smul,split_at hr hs ht nz]

private theorem radius (no : offset f u v ≠ 0) (hh : 0 ≤ r - ‖foot r s t u v‖^2) :
    ‖place r s t f u v‖^2 = r := by
  have nz := pow_ne_zero 2 (norm_ne_zero_iff.mpr no)
  rw [place,norm_add_sq_real,real_inner_smul_right,orthogonal,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (div_nonneg hh (sq_nonneg _)),
    div_mul_cancel₀ _ nz]
  ring

private theorem by_moment (hr : ‖f‖^2 = r) (h : ⟪f,u⟫_ℝ = moment r s u) :
    ‖f-u‖^2 = s := by
  rw [norm_sub_sq_real,hr,h,moment]
  ring

theorem places (nz : cp u v ≠ 0) (no : offset f u v ≠ 0)
    (hh : 0 ≤ r - ‖foot r s t u v‖^2) :
    ‖place r s t f u v‖^2 = r ∧
    ‖place r s t f u v - u‖^2 = s ∧ ‖place r s t f u v - v‖^2 = t := by
  have hr := radius no hh
  obtain ⟨hu,hv⟩ := foot_moments r s t nz
  refine ⟨hr,by_moment hr ?_,by_moment hr ?_⟩
  · rw [place,inner_add_left,hu,real_inner_smul_left,offset,real_inner_smul_left,
      real_inner_smul_left,Hinge.normal_left]
    simp
  rw [place,inner_add_left,hv,real_inner_smul_left,offset,real_inner_smul_left,
    real_inner_smul_left,Hinge.normal_right]
  simp

assert_kernel_only fixed
assert_kernel_only places

end Tri

/-- Retain the side of the plane selected by x while imposing squared
distances r, s and t from a, b and c respectively. -/
def tri (r s t : ℝ) (x a b c : V) : V :=
  a + Tri.place r s t (x-a) (b-a) (c-a)

theorem tri_places {r s t : ℝ} {x a b c : V}
    (nz : cp (b-a) (c-a) ≠ 0) (no : Tri.offset (x-a) (b-a) (c-a) ≠ 0)
    (hh : 0 ≤ r - ‖Tri.foot r s t (b-a) (c-a)‖^2) :
    ‖tri r s t x a b c - a‖^2 = r ∧ ‖tri r s t x a b c - b‖^2 = s ∧
    ‖tri r s t x a b c - c‖^2 = t := by
  have e (y : V) : tri r s t x a b c - y =
      Tri.place r s t (x-a) (b-a) (c-a) - (y-a) := by unfold tri; abel
  rw [e a,sub_self,sub_zero,e b,e c]
  exact Tri.places nz no hh

assert_kernel_only tri_places
end
end TetraStereo.Combinatorics.Universal.Packing
