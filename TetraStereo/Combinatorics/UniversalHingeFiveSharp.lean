import TetraStereo.Combinatorics.UniversalHingeFive
import TetraStereo.Combinatorics.UniversalHingeSpatial

/-!
# Equality geometry of the five-site bound

Two poles separated by 2y and an equilateral triangle of circumradius 2x
share a center. Their axes are orthogonal, with y² = 3x². Each pole-to-rim
distance is minimal and each within-part distance is maximal.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Five
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def bipyramid (x y : ℝ) : Fin 5 → V :=
  ![!₂[0,0,y], !₂[0,0,-y], !₂[2*x,0,0], !₂[-x,y,0], !₂[-x,-y,0]]

def junctions : Fin 5 → V := bipyramid (Real.sqrt (16/57)) (Real.sqrt (48/57))

private theorem coord (a b : V) : ‖a-b‖^2 =
    (a 0-b 0)^2 + (a 1-b 1)^2 + (a ⟨2,by decide⟩-b ⟨2,by decide⟩)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

private theorem bipyramid_sq {x y : ℝ} (hx : x^2 = 16/57) (hy : y^2 = 48/57)
    (i j : Fin 5) (ne : i ≠ j) :
    ‖bipyramid x y i - bipyramid x y j‖^2 =
      if i.val < 2 ↔ j.val < 2 then 192/57 else 112/57 := by
  rw [coord]
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim (ne rfl)
    | norm_num [bipyramid]; linarith only [hx,hy]

theorem junctions_sq (i j : Fin 5) (ne : i ≠ j) :
    ‖junctions i - junctions j‖^2 =
      if i.val < 2 ↔ j.val < 2 then 192/57 else 112/57 :=
  bipyramid_sq (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num)) i j ne

theorem junctions_range (i j : Fin 5) (ne : i ≠ j) :
    112/57 ≤ ‖junctions i - junctions j‖^2 ∧ ‖junctions i - junctions j‖^2 ≤ 192/57 := by
  rw [junctions_sq i j ne]
  split <;> norm_num

theorem junctions_dist (i j : Fin 5) (ne : i ≠ j) :
    1 < ‖junctions i - junctions j‖ ∧ ‖junctions i - junctions j‖ < 2 := by
  obtain ⟨a,b⟩ := junctions_range i j ne
  constructor <;> nlinarith [norm_nonneg (junctions i - junctions j)]

theorem junctions_inj : Function.Injective junctions := by
  intro i j h
  by_contra ne
  have a := (junctions_dist i j ne).1
  rw [h,sub_self,norm_zero] at a
  norm_num at a

theorem short_bent {a b c : V} (ab : 1 < ‖b-a‖ ∧ ‖b-a‖ < 2)
    (ac : 1 < ‖c-a‖ ∧ ‖c-a‖ < 2) (bc : 1 < ‖c-b‖ ∧ ‖c-b‖ < 2) :
    Bent a b c := by
  intro h
  have positive : 0 < ‖b-a‖ := by linarith
  obtain ⟨t,e⟩ := parallel_of_normal_zero (norm_pos_iff.mp positive) h
  have f : c-b = (t-1) • (b-a) := by rw [sub_smul,one_smul,← e]; abel
  rw [e,norm_smul,Real.norm_eq_abs] at ac
  rw [f,norm_smul,Real.norm_eq_abs] at bc
  rcases le_total t 0 with a|a
  · rw [abs_of_nonpos a] at ac
    rw [abs_of_nonpos (by linarith : t-1 ≤ 0)] at bc
    linarith
  rw [abs_of_nonneg a] at ac
  rcases le_total (t-1) 0 with b|b
  · rw [abs_of_nonpos b] at bc
    linarith
  rw [abs_of_nonneg b] at bc
  linarith

theorem junctions_bent (i j k : Fin 5) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Bent (junctions i) (junctions j) (junctions k) :=
  short_bent (junctions_dist j i ij.symm) (junctions_dist k i ik.symm) (junctions_dist k j jk.symm)

assert_kernel_only junctions_sq
assert_kernel_only junctions_range
assert_kernel_only junctions_dist
assert_kernel_only junctions_inj
assert_kernel_only short_bent
assert_kernel_only junctions_bent
end
end TetraStereo.Combinatorics.Universal.Hinge.Five
