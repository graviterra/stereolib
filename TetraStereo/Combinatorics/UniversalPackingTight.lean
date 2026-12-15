import TetraStereo.Combinatorics.UniversalPackingAngles

/-!
# A span-sensitive bound for the middle bridge

Project along the middle unit bond of a path of three. Keeping the
actual first span in this projection recovers at least its excess
over the lower endpoint of the span interval after squaring.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Hinge Hinge.Gap

theorem span_excess {a b y m : V} {c : ℝ}
    (hc : 0 ≤ c) (ab : ‖a-b‖ = 1) (yb : ‖y-b‖ = 1)
    (lo : 2+2*c ≤ ‖a-y‖^2) (bend : ⟪b-y,m-y⟫_ℝ ≤ -c) :
    (1+2*c)^2 + (‖a-y‖^2-(2+2*c)) ≤ ‖a-m‖^2 := by
  have e := norm_sub_sq_real (a-b) (y-b)
  rw [sub_sub_sub_cancel_right,ab,yb] at e
  have p := three_bonds (a:=a) (u:=⟪a-b,y-b⟫_ℝ) (v:=-c)
    (by rw [norm_sub_rev];exact yb) le_rfl bend
  have z : 1+2*c+(‖a-y‖^2-(2+2*c))/2 ≤ ‖a-m‖ := by linarith only [p,e]
  have g := sub_nonneg.mpr lo
  apply le_trans _ (pow_le_pow_left₀ (by positivity) z 2)
  linarith only [mul_nonneg hc g,sq_nonneg (‖a-y‖^2-(2+2*c))]

theorem center_mean {p : Fin 3 → V} {i : Fin 3} {y M : V} {w : Fin 3 → ℝ} {l t : ℝ}
    (hw : ∀ j, 0 ≤ w j) (sw : ∑ j, w j = 1) (wi : w i = 0)
    (at_i : ‖p i-M‖ = 1)
    (far : ∀ j, j ≠ i → t+(‖p j-y‖^2-l) ≤ ‖p j-M‖^2) :
    t-1+‖p i-y‖^2-l ≤ 2*⟪y-M,(∑ j, w j • p j)-p i⟫_ℝ := by
  have each (j : Fin 3) : w j * (t-1+‖p i-y‖^2-l) ≤ 2 * ⟪y-M,w j • (p j-p i)⟫_ℝ := by
    by_cases e : j=i
    · simp [e,wi]
    have d (k : Fin 3) : ‖p k-y‖^2 = ‖p k-M‖^2 - 2*⟪y-M,p k-M⟫_ℝ + ‖y-M‖^2 := by
      have h := norm_sub_sq_real (y-M) (p k-M)
      rw [sub_sub_sub_cancel_right,norm_sub_rev y (p k)] at h
      linarith only [h]
    have g : t-1+‖p i-y‖^2-l ≤ 2*⟪y-M,p j-p i⟫_ℝ := by
      rw [← sub_sub_sub_cancel_right (p j) (p i) M,inner_sub_right]
      have hi := d i
      rw [at_i] at hi
      linarith only [hi,d j,far j e]
    rw [real_inner_smul_right,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left g (hw j)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  rw [← Finset.sum_mul,sw,one_mul,← Finset.mul_sum,← inner_sum] at h
  simpa only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sw,one_smul] using h

private theorem combine {A B X M : V} {K w g r : ℝ} (pr : 0 < r) (lr : r ≤ 1)
    (cen : K+g ≤ 2*⟪X-M,A⟫_ℝ) (out : K-w ≤ 2*⟪X-M+B,A⟫_ℝ) :
    r*(K-r*w+(1-r)*g) ≤ 2*⟪X-M+r • B,r • A⟫_ℝ := by
  rw [inner_add_left] at out
  rw [real_inner_smul_right,inner_add_left,real_inner_smul_left,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ pr.le
  linarith only [mul_le_mul_of_nonneg_left cen (sub_nonneg.mpr lr),
    mul_le_mul_of_nonneg_left out pr.le]

theorem tight_opposed {A B X Y M : V} {K w l r : ℝ}
    (pr : 0 < r) (lr : r ≤ 1) (hr : 1/8 ≤ r*(1-r))
    (lo : l ≤ ‖Y-X‖^2) (x : 0 < ⟪Y-X,A⟫_ℝ) (y : 0 < ⟪X-Y,B⟫_ℝ)
    (opp : ⟪B,A⟫_ℝ = -(‖A‖*‖B‖))
    (cx : K+(‖Y-X‖^2-l) ≤ 2*⟪Y-M,A⟫_ℝ)
    (cy : K+(‖Y-X‖^2-l) ≤ 2*⟪X-M,B⟫_ℝ)
    (ox : K-w ≤ 2*⟪Y-M+B,A⟫_ℝ) (oy : K-w ≤ 2*⟪X-M+A,B⟫_ℝ) :
    r*K ≤ r^2*w + l/8 := by
  have e := opposed_bound (X:=X) (Y:=Y) (M:=M)
    (by rw [real_inner_smul_right];exact mul_pos pr x)
    (by rw [real_inner_smul_right];exact mul_pos pr y)
    (by rw [real_inner_smul_right,real_inner_smul_left,opp,norm_smul,norm_smul,
          Real.norm_eq_abs,abs_of_pos pr];ring)
    (combine pr lr cx ox) (combine pr lr cy oy)
  linarith only [e,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr lo)]

assert_kernel_only span_excess
assert_kernel_only center_mean
assert_kernel_only tight_opposed
end
end TetraStereo.Combinatorics.Universal.Packing
