import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuContrast

/-! # Force a zero of the bilinear measurement map and normalize it
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {J K H T : Type*} [Fintype J] [Fintype K] [Fintype H] [Fintype T]
  {U : RVec J →ₗ[ℝ] RVec H} {V : RVec K →ₗ[ℝ] RVec H}
  {p q : ℕ}

theorem odd_kernel (U : RVec J →ₗ[ℝ] RVec H) (V : RVec K →ₗ[ℝ] RVec H)
    (L : T → Reading H) (a : Fintype.card J = p+1) (b : Fintype.card K = q+1)
    (r : (((p+q).choose p : ℕ) : ZMod 2) ≠ 0) (d : Fintype.card T < p+q) :
    ∃ x ≠ (0 : RVec J), ∃ y ≠ (0 : RVec K),
      against (U x) (V y) = 0 ∧ ∀ j, L j (skew (U x) (V y)) = 0 := by
  let R (z : RVec J × RVec K) := (U z.1,V z.2)
  have w : Continuous R :=
    (U.continuous_of_finiteDimensional.comp continuous_fst).prodMk
      (V.continuous_of_finiteDimensional.comp continuous_snd)
  obtain ⟨x,m,y,n,u⟩ := Fan.odd_zero a b r (I := Option T) (by simpa using d)
    ((continuous_contrast L).comp w)
    (fun x y => by simp only [Function.comp_apply,R,map_neg]; exact neg_first ..)
    (fun x y => by simp only [Function.comp_apply,R,map_neg]; exact neg_second ..)
  exact ⟨x,m,y,n,congrFun u none,fun j => congrFun u (some j)⟩

theorem odd_normal (u : Function.Injective U) (v : Function.Injective V)
    (L : T → Reading H) (a : Fintype.card J = p+1) (b : Fintype.card K = q+1)
    (r : (((p+q).choose p : ℕ) : ZMod 2) ≠ 0) (d : Fintype.card T < p+q) :
    ∃ x y, Rivals (wave (U x) (V y)) (wave (U x) (-(V y))) ∧
      (∀ j, L j (gram (vector (wave (U x) (V y)))) =
        L j (gram (vector (wave (U x) (-(V y)))))) := by
  obtain ⟨x,m,y,n,e,h⟩ := odd_kernel U V L a b r d
  obtain ⟨s,f⟩ := normalize (u := U x) (fun i => m (u (i.trans (map_zero U).symm)))
  obtain ⟨t,g⟩ := normalize (u := V y) (fun i => n (v (i.trans (map_zero V).symm)))
  obtain ⟨l,k,o⟩ := orthogonal f g (by rw [dot_scale,map_smul,e,smul_zero,smul_zero])
  refine ⟨s • x,t • y,?_⟩
  rw [map_smul,map_smul]
  refine ⟨⟨conj_wave _ _,l,k,o,distinct l o⟩,?_⟩
  intro j
  apply sub_eq_zero.mp
  rw [←map_sub,skew_gram,left_scale,map_smul,map_smul,map_smul,h,smul_zero,smul_zero]

assert_kernel_only odd_normal
end
end TetraStereo.Clar.Six.Menu
