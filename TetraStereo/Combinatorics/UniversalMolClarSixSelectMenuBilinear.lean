import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuPatch

/-! # A necessary real bilinear map from any separating list
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {J H T : Type*} [Fintype H]

def test (L : T → Reading H) (x : RVec H) : RVec H →ₗ[ℝ] RVec (Option T) :=
  LinearMap.pi (fun i => i.elim (against x) (fun j => (L j).comp (skew x)))

theorem test_eval (L : T → Reading H) (x y : RVec H) :
    test L x y = contrast L (x,y) := by
  funext i
  cases i <;> rfl

theorem test_add (L : T → Reading H) (x y : RVec H) :
    test L (x+y) = test L x + test L y := by
  apply LinearMap.ext
  intro z
  funext i
  cases i with
  | none =>
    change against (x+y) z = against x z + against y z
    rw [symmetry,map_add,symmetry x,symmetry y]
  | some j =>
    change L j (skew (x+y) z) = L j (skew x z) + L j (skew y z)
    rw [transpose,map_add,neg_add,map_add,transpose x,transpose y]

theorem test_smul (L : T → Reading H) (x : RVec H) (a : ℝ) :
    test L (a • x) = a • test L x := by
  apply LinearMap.ext
  intro z
  funext i
  cases i with
  | none => exact dot_scale ..
  | some j =>
    change L j (skew (a • x) z) = a • L j (skew x z)
    rw [left_scale,map_smul]

def bilinear (L : T → Reading H) : RVec H →ₗ[ℝ] RVec H →ₗ[ℝ] RVec (Option T) where
  toFun x := test L x
  map_add' := test_add L
  map_smul' a x := test_smul L x a

theorem collide {x y : RVec H} {L : T → Reading H} (m : x ≠ 0) (n : y ≠ 0)
    (e : bilinear L x y = 0) :
    ∃ s t : ℝ, Rivals (wave (s • x) (t • y)) (wave (s • x) (-(t • y))) ∧
      ∀ j, L j (gram (vector (wave (s • x) (t • y)))) =
        L j (gram (vector (wave (s • x) (-(t • y))))) := by
  obtain ⟨s,f⟩ := normalize m
  obtain ⟨t,g⟩ := normalize n
  have z : bilinear L (s • x) (t • y) = 0 := by rw [map_smul,map_smul,LinearMap.smul_apply,e,
    smul_zero,smul_zero]
  obtain ⟨u,v,w⟩ := orthogonal f g (congrFun z none)
  refine ⟨s,t,⟨conj_wave _ _,u,v,w,distinct u w⟩,fun j => ?_⟩
  apply sub_eq_zero.mp
  rw [←map_sub,skew_gram]
  exact congrFun z (some j)

assert_kernel_only collide
end
end TetraStereo.Clar.Six.Menu
