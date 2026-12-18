import TetraStereo.Combinatorics.UniversalMolClarSixCurvePatch

/-! # Conjugate obstructions in every subspace with a real basis
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Menu Inertia Quantum
variable {H J T : Type*} {F : (J → ℂ) →ₗ[ℂ] (H → ℂ)}

def RealBasis (F : (J → ℂ) →ₗ[ℂ] (H → ℂ)) :=
  ∀ x : RVec J, ∀ s, conj (F (fun i => (x i : ℂ)) s) = F (fun i => (x i : ℂ)) s

def underlying (F : (J → ℂ) →ₗ[ℂ] (H → ℂ)) : RVec J →ₗ[ℝ] RVec H where
  toFun x := fun s => (F (fun i => (x i : ℂ)) s).re
  map_add' x y := by
    have e : (fun i => ((x+y) i : ℂ)) = (fun i => (x i : ℂ)) + (fun i => (y i : ℂ)) := by
      funext i; simp
    rw [e,map_add]
    funext s; simp
  map_smul' r x := by
    have e : (fun i => ((r • x) i : ℂ)) = (r : ℂ) • (fun i => (x i : ℂ)) := by
      funext i; simp
    rw [e,map_smul]
    funext s; simp

theorem real_eq (b : RealBasis F) (x : RVec J) (s : H) :
    (underlying F x s : ℂ) = F (fun i => (x i : ℂ)) s :=
  Complex.conj_eq_iff_re.mp (b x s)

theorem underlying_inj (b : RealBasis F) (i : Function.Injective F) :
    Function.Injective (underlying F) := by
  intro x y h
  have u : F (fun j => (x j : ℂ)) = F (fun j => (y j : ℂ)) := by
    funext s
    rw [←real_eq b,←real_eq b,h]
  exact funext fun j => Complex.ofReal_injective (congrFun (i u) j)

theorem real_wave (b : RealBasis F) (x y : RVec J) :
    F (wave x y) = wave (underlying F x) (underlying F y) := by
  have e : wave x y = (fun j => (x j : ℂ)) + Complex.I • (fun j => (y j : ℂ)) :=
    funext fun j => wave_eq _ _ _
  funext s
  rw [e,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,wave_eq,real_eq b,real_eq b]

variable [Fintype J] [Fintype T] [Fintype H] {d : ℕ}

theorem real_rivals (b : RealBasis F) (i : Function.Injective F)
    (u : 2^d < Fintype.card J) (v : Fintype.card J ≤ 2^(d+1))
    (L : T → Reading H) (m : Fintype.card T < 2^(d+1)-1) :
    ∃ x y : J → ℂ, Rivals (F x) (F y) ∧
      ∀ j, L j (gram (vector (F x))) = L j (gram (vector (F y))) := by
  obtain ⟨p,q,a,t,r,e,_,_⟩ := power_parameters u v
  obtain ⟨x,y,s,_,l⟩ := combined (underlying_inj b i) (fun _ : Empty => 0) L a t r
    (by simpa [toll,e] using m)
  refine ⟨wave x y,wave x (-y),?_⟩
  rw [real_wave b,real_wave b,map_neg]
  exact ⟨s,l⟩

assert_kernel_only real_rivals
end
end TetraStereo.Clar.Six.Curve
