import TetraStereo.Combinatorics.HexagonOrbitFrame
import TetraStereo.Combinatorics.UniversalStereo

/-!
# An integral distance table with eight labels in general position

Take eight successive points on the moment curve. The determinant on
any ordered four labels is the product of their six index differences.
Its sign changes under inversion. Products of two signed determinants
are determined by the table, even when their origins differ.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Sharp

open HexagonStrip HexagonOrbit
open scoped InnerProductSpace
abbrev Label := Fin 8

def tableZ (i j : Label) : ℤ :=
  let x := (i.val : ℤ)
  let y := (j.val : ℤ)
  (x-y)^2 + (x^2-y^2)^2 + (x^3-y^3)^2

noncomputable section

def D (i j : Label) : ℝ := tableZ i j

def p (i : Label) : V :=
  let x := (i.val : ℝ)
  !₂[x,x^2,x^3]

theorem p_injective : Function.Injective p := by
  intro i j eq
  have h : (i.val:ℝ) = j.val := congrArg (fun v : V => v 0) eq
  exact Fin.ext (by exact_mod_cast h)

theorem p_table (i j : Label) : ‖p i-p j‖^2 = D i j := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [D,tableZ,p,Fin.sum_univ_succ]
  ring

theorem neg_table (i j : Label) : ‖-p i - -p j‖^2 = D i j := by
  rw [show -p i - -p j = -(p i-p j) by abel, norm_neg,p_table]

def vol (q : Label → V) (a b c d : Label) := det (q b-q a) (q c-q a) (q d-q a)

theorem reflected (q : Label → V) (a b c d : Label) :
    vol (-q) a b c d = -vol q a b c d := by
  simp [vol,det]
  ring

theorem vandermonde (a b c d : Label) :
    let w := (a.val:ℝ)
    let x := (b.val:ℝ)
    let y := (c.val:ℝ)
    let z := (d.val:ℝ)
    vol p a b c d = (x-w)*(y-w)*(z-w)*(y-x)*(z-x)*(z-y) := by
  simp [vol,p,det]
  ring

theorem general_position (a b c d : Label) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : vol p a b c d ≠ 0 := by
  have diff {i j : Label} (h : i ≠ j) : (j.val:ℝ) - i.val ≠ 0 := by
    intro hz
    have eq := sub_eq_zero.mp hz
    exact h.symm (Fin.ext (by exact_mod_cast eq))
  rw [vandermonde]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (diff ab) (diff ac)) (diff ad)) (diff bc)) (diff bd)) (diff cd)

theorem first_vol : vol p 0 1 2 3 = 12 := by norm_num [vandermonde]
theorem last_vol : vol p 4 5 6 7 = 12 := by norm_num [vandermonde]

private theorem cross (a b c d : V) :
    2 * ⟪a-b,c-d⟫_ℝ = ‖a-d‖^2 + ‖b-c‖^2 - ‖a-c‖^2 - ‖b-d‖^2 := by
  simp only [inner_sub_left,inner_sub_right,norm_sub_sq_real]
  ring

theorem volume_product {q : Label → V} (h : ∀ i j, ‖q i-q j‖^2 = D i j) :
    vol q 0 1 2 3 * vol q 4 5 6 7 = 144 := by
  have gram (i j k l : Label) :
      ⟪q i-q j,q k-q l⟫_ℝ = ⟪p i-p j,p k-p l⟫_ℝ := by
    apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    simp only [cross,h,p_table]
  have eq : vol q 0 1 2 3 * vol q 4 5 6 7 = vol p 0 1 2 3 * vol p 4 5 6 7 := by
    simp only [vol,mixed_gram,gram]
  rw [eq,first_vol,last_vol]
  norm_num

assert_kernel_only p_injective
assert_kernel_only p_table
assert_kernel_only general_position
assert_kernel_only volume_product

end
end TetraStereo.Combinatorics.UniversalStereo.Atlas.Sharp
