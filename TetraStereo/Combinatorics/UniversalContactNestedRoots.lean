import TetraStereo.Combinatorics.UniversalContactBranch

/-!
# The two contact roots have fixed product

As the shared squared distance s increases, the two possible squared
tip separations have product (a-b)² and sum 2(a+b)-4ab/(4-s). The
product fixes their geometric mean at |a-b|. In particular the two
branches stay on opposite sides of this value, including tangencies.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

variable {s H a b : ℝ}

section Roots
variable (ha : 0 < a) (hb : 0 < b) (ht : H < 4) (ca : H ≤ 4-a) (cb : H ≤ 4-b)
include ha hb ht ca cb

private theorem roots (cap : s ≤ H) :
    let x := branch H a b true s
    let y := branch H a b false s
    0 ≤ x ∧ x ≤ y ∧ x*y = (a-b)^2 ∧
    (4-s)*(x+y) = 2*(4-s)*(a+b)-4*a*b := by
  let M := 4-s
  let X := branch H a b true s
  let Y := branch H a b false s
  let R := Real.sqrt (4*a*b*(M-a)*(M-b))
  have hm : 0 < M := sub_pos.mpr (cap.trans_lt ht)
  have ma : 0 ≤ M-a := by unfold M; linarith only [ca,cap]
  have mb : 0 ≤ M-b := by unfold M; linarith only [cb,cap]
  have rr : R^2 = 4*a*b*(M-a)*(M-b) := Real.sq_sqrt (by positivity)
  have x : M*X = M*(a+b)-2*a*b-R := by
    have h : M*(a+b-X)-2*a*b = R := branch_offset a b true cap ht
    linarith only [h]
  have y : M*Y = M*(a+b)-2*a*b+R := by
    have h : M*(a+b-Y)-2*a*b = -R := branch_offset a b false cap ht
    linarith only [h]
  have xy : X ≤ Y := by
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith only [x,y,show 0 ≤ R from Real.sqrt_nonneg _]
  have prod : X*Y = (a-b)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm.ne')
    rw [sq,mul_mul_mul_comm M M X Y,x,y]
    linarith only [rr]
  have sum : M*(X+Y) = 2*M*(a+b)-4*a*b := by linarith only [x,y]
  have nn : 0 ≤ X := by
    by_contra! neg
    have yp : 0 < Y := by
      have z : 0 ≤ M*(X+Y) := by
        linarith only [sum,mul_nonneg ha.le mb,mul_nonneg hb.le ma]
      linarith only [neg,nonneg_of_mul_nonneg_right z hm]
    exact (mul_neg_of_neg_of_pos neg yp).not_ge (prod.symm ▸ sq_nonneg _)
  exact ⟨nn,xy,prod,sum⟩

theorem branch_product (cap : s ≤ H) :
    branch H a b true s * branch H a b false s = (a-b)^2 :=
  (roots ha hb ht ca cb cap).2.2.1

theorem branch_sum (cap : s ≤ H) :
    branch H a b true s + branch H a b false s = 2*(a+b)-4*a*b/(4-s) := by
  have hm := sub_pos.mpr (cap.trans_lt ht)
  apply mul_left_cancel₀ hm.ne'
  rw [mul_sub,mul_div_cancel₀ _ hm.ne']
  linarith only [(roots ha hb ht ca cb cap).2.2.2]

theorem branch_nonneg (cap : s ≤ H) (P : Bool) : 0 ≤ branch H a b P s := by
  obtain ⟨nn,xy,_⟩ := roots ha hb ht ca cb cap
  cases P
  · exact nn.trans xy
  exact nn

theorem branch_bounds (cap : s ≤ H) :
    branch H a b true s ≤ |a-b| ∧ |a-b| ≤ branch H a b false s := by
  obtain ⟨nn,xy,prod,_⟩ := roots ha hb ht ca cb cap
  rw [← sq_le_sq₀ nn (abs_nonneg _),← sq_le_sq₀ (abs_nonneg _) (nn.trans xy),sq_abs,← prod]
  exact ⟨by rw [sq]; exact mul_le_mul_of_nonneg_left xy nn,
    by rw [sq]; exact mul_le_mul_of_nonneg_right xy (nn.trans xy)⟩

theorem branch_circle (cap : s ≤ H) (P : Bool) :
    (4-s)*(4*a*b-(a+b-branch H a b P s)^2) = 4*a*b*branch H a b P s := by
  obtain ⟨_,_,prod,sum⟩ := roots ha hb ht ca cb cap
  cases P
  · linear_combination (4-s)*prod - (branch H a b false s)*sum
  linear_combination (4-s)*prod - (branch H a b true s)*sum

end Roots

assert_kernel_only branch_product
assert_kernel_only branch_sum
assert_kernel_only branch_nonneg
assert_kernel_only branch_bounds
assert_kernel_only branch_circle

end TetraStereo.Combinatorics.Universal.Flip.Fan
