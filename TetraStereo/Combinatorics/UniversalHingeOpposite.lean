import TetraStereo.Combinatorics.UniversalHingeSpatial

/-!
# The two triangle heights point in opposite directions

The exceptional vertex of each part looks toward the other triangle.
Testing also against its opposite average subtracts twice the product
of the heights. The smaller height then gives a sharp bound.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

namespace Gap

theorem opposing {A B X Y : V} {m n : ℝ} (hn : n ≠ 0) (dep : n • B = m • A)
    (x : 0 < ⟪Y-X,A⟫_ℝ) (y : 0 < ⟪X-Y,B⟫_ℝ) :
    ⟪B,A⟫_ℝ = -(‖A‖*‖B‖) := by
  have e : B = (m/n) • A := by
    rw [div_eq_inv_mul,mul_smul,← dep,inv_smul_smul₀ hn]
  rw [e,real_inner_smul_right,← neg_sub Y X,inner_neg_left] at y
  have neg : m/n < 0 := by
    by_contra! h
    exact y.not_ge (mul_nonpos_of_nonneg_of_nonpos h (neg_nonpos.mpr x.le))
  rw [e,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_neg neg]
  ring

theorem smaller {α β R h D : ℝ} (order : α ≤ β) (a : 0 ≤ α) (hp : 0 ≤ h)
    (cap : 2*h ≤ R) (prod : α*β ≤ h^2) (bound : D ≤ 2*(R*α-α*β)) :
    D ≤ 2*R*h-2*h^2 := by
  have le : α ≤ h := by nlinarith [mul_le_mul_of_nonneg_left order a]
  have pos : 0 ≤ (h-α)*(R-h-α) := mul_nonneg (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left order a]

theorem averaged {p : Fin 3 → V} {w : Fin 3 → ℝ} (X A : V)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1) {D : ℝ}
    (h : ∀ i, D ≤ 2*⟪p i-X,A⟫_ℝ) :
    D ≤ 2*⟪(∑ i, w i • p i)-X,A⟫_ℝ := by
  have each (i : Fin 3) : w i*D ≤ 2*⟪w i • (p i-X),A⟫_ℝ := by
    rw [real_inner_smul_left,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (h i) (hw i)
  have g := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  rw [← Finset.sum_mul,sw,one_mul,← Finset.mul_sum,← sum_inner] at g
  simpa only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sw,one_smul] using g

theorem heights {X Y A B : V} {R h D m n : ℝ} (hn : n ≠ 0)
    (d : 0 < D) (cap : 2*h ≤ R) (hp : 0 ≤ h) (dist : ‖X-Y‖ ≤ R)
    (dep : n • B = m • A) (prod : ‖A‖*‖B‖ ≤ h^2)
    (zx : D ≤ 2*⟪Y-X,A⟫_ℝ) (zy : D ≤ 2*⟪X-Y,B⟫_ℝ)
    (ax : D ≤ 2*⟪(Y-X)+B,A⟫_ℝ) (ay : D ≤ 2*⟪(X-Y)+A,B⟫_ℝ) :
    D ≤ 2*R*h-2*h^2 := by
  have neg := opposing (X:=X) (Y:=Y) hn dep (by linarith) (by linarith)
  rw [inner_add_left,neg] at ax
  rw [inner_add_left,real_inner_comm B A,neg] at ay
  rcases le_total ‖A‖ ‖B‖ with le|le
  · apply smaller le (norm_nonneg _) hp cap prod
    have z := real_inner_le_norm (Y-X) A
    rw [norm_sub_rev] at z
    linarith [mul_le_mul_of_nonneg_right dist (norm_nonneg A)]
  apply smaller le (norm_nonneg _) hp cap (by rwa [mul_comm])
  linarith [real_inner_le_norm (X-Y) B,mul_le_mul_of_nonneg_right dist (norm_nonneg B)]

assert_kernel_only opposing
assert_kernel_only smaller
assert_kernel_only averaged
assert_kernel_only heights
end Gap
end
end TetraStereo.Combinatorics.Universal.Hinge
