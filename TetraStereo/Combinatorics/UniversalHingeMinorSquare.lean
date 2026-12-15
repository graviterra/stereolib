import TetraStereo.Combinatorics.UniversalHingeMinor
import TetraStereo.Combinatorics.UniversalHingeSpatial

/-!
# A strict metric with an unavoidable crossing on the complete four-site graph

The six distances of a 3 by 4 rectangle are integers. An injective
spatial realization exists. Nevertheless every realization, even in
higher dimension, has an interior crossing of the two diagonal bonds.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Minor
open HexagonStrip
open scoped InnerProductSpace

def rectangle : Color → Color → ℚ :=
  ![![0,3,5,4],![3,0,4,5],![5,4,0,3],![4,5,3,0]]

theorem rectangle_strict : StrictTable rectangle := by
  have span : ∀ i j : Color, i ≠ j → 3 ≤ rectangle i j ∧ rectangle i j ≤ 5 := by
    decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,fun i j h => ?_,fun i j k a b c => ?_⟩
  · linarith [(span i j h).1]
  linarith [(span i j a).1,(span j k b).1,(span i k c).2]

noncomputable def corners : Color → V :=
  ![!₂[0,0,0],!₂[3,0,0],!₂[3,4,0],!₂[0,4,0]]

theorem rectangle_distance (i j : Color) : ‖corners i-corners j‖ = (rectangle i j : ℝ) := by
  by_cases h : i = j
  · rw [h,sub_self,norm_zero,rectangle_strict.self]
    simp
  have pos : 0 < (rectangle i j : ℝ) := by exact_mod_cast rectangle_strict.pos i j h
  have e : ‖corners i-corners j‖^2 = (rectangle i j : ℝ)^2 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [corners,rectangle,Fin.sum_univ_succ]
  nlinarith [norm_nonneg (corners i-corners j)]

theorem rectangle_fits : Function.Injective corners ∧
    ∀ i j, i ≠ j → ‖corners i-corners j‖ = (rectangle i j : ℝ) := by
  refine ⟨fun i j h => ?_,fun i j _ => rectangle_distance i j⟩
  by_contra ne
  have g : 0 < (rectangle i j : ℝ) := by exact_mod_cast rectangle_strict.pos i j ne
  rw [← rectangle_distance,h,sub_self,norm_zero] at g
  exact lt_irrefl _ g

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem rectangle_forced (p : Color → E)
    (fit : ∀ i j, i ≠ j → ‖p i-p j‖ = (rectangle i j : ℝ)) :
    p 0 + (1/2:ℝ) • (p 2-p 0) = p 1 + (1/2:ℝ) • (p 3-p 1) := by
  have e (a b c d : E) : ‖a-c‖^2 + ‖b-d‖^2 + ‖a+c-(b+d)‖^2 =
      ‖a-b‖^2 + ‖a-d‖^2 + ‖c-b‖^2 + ‖c-d‖^2 := by
    simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,inner_add_right]
    ring
  have g := e (p 0) (p 1) (p 2) (p 3)
  rw [fit 0 2 (by decide),fit 1 3 (by decide),fit 0 1 (by decide),fit 0 3 (by decide),
    fit 2 1 (by decide),fit 2 3 (by decide)] at g
  rw [show rectangle 0 2 = 5 by decide +kernel,show rectangle 1 3 = 5 by decide +kernel,
    show rectangle 0 1 = 3 by decide +kernel,show rectangle 0 3 = 4 by decide +kernel,
    show rectangle 2 1 = 4 by decide +kernel,show rectangle 2 3 = 3 by decide +kernel] at g
  norm_num at g
  have eq := sub_eq_zero.mp g
  calc
    _ = (1/2:ℝ) • (p 0+p 2) := by module
    _ = (1/2:ℝ) • (p 1+p 3) := by rw [eq]
    _ = _ := by module

theorem rectangle_not_clean (p : Color → V)
    (fit : ∀ i j, i ≠ j → ‖p i-p j‖ = (rectangle i j : ℝ))
    (G : Scene) (ac : G.Links (p 0) (p 2)) (bd : G.Links (p 1) (p 3)) :
    ¬ Clean G := by
  have distinct (i j : Color) (h : i ≠ j) : p i ≠ p j := by
    have g : 0 < (rectangle i j : ℝ) := by exact_mod_cast rectangle_strict.pos i j h
    rw [← fit i j h] at g
    exact sub_ne_zero.mp (norm_pos_iff.mp g)
  have far : Far (p 0) (p 2) (p 1) (p 3) :=
    ⟨distinct 0 1 (by decide),distinct 0 3 (by decide),
      distinct 2 1 (by decide),distinct 2 3 (by decide)⟩
  exact fun h => (h.good ac bd far).1.disjoint _ _ (rectangle_forced p fit)

assert_kernel_only rectangle_strict
assert_kernel_only rectangle_distance
assert_kernel_only rectangle_fits
assert_kernel_only rectangle_forced
assert_kernel_only rectangle_not_clean
end TetraStereo.Combinatorics.Universal.Hinge.Minor
