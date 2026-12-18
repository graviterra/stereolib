import TetraStereo.Combinatorics.UniversalMolClarSixBethePreimage

/-! # Orthogonalizing a conjugate pair preserves every exact equality
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Menu Quantum Inertia
variable {J H : Type*} {U : RVec J →ₗ[ℝ] RVec H} {x y : RVec J}

theorem skew_self (v : RVec H) : Menu.skew v v = 0 := by
  funext s t
  simp [Menu.skew]

theorem skew_zero (v : RVec H) : Menu.skew 0 v = 0 := by
  rw [transpose,map_zero,neg_zero]

variable [Fintype H]

theorem scaled {v : RVec H} (m : v ≠ 0) : ∃ s : ℝ, s ≠ 0 ∧
    against (s • v) (s • v) = 1/2 := by
  obtain ⟨s,e⟩ := Menu.normalize m
  refine ⟨s,?_,e⟩
  rintro rfl
  norm_num at e

theorem perpendicular (h : Menu.skew (U x) (U y) ≠ 0) :
    ∃ z : RVec J, against (U x) (U z) = 0 ∧
      Menu.skew (U x) (U z) = Menu.skew (U x) (U y) := by
  have m : U x ≠ 0 := fun e => h (by rw [e,skew_zero])
  let c := against (U x) (U y) / against (U x) (U x)
  refine ⟨y - c • x,?_⟩
  rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,map_sub,map_smul,skew_self,
    smul_zero,sub_zero]
  exact ⟨sub_eq_zero.mpr (div_mul_cancel₀ _ (Menu.positive m).ne').symm,rfl⟩

theorem orthogonalize (h : Menu.skew (U x) (U y) ≠ 0) :
    ∃ p q : RVec J, ∃ c : ℝ, c ≠ 0 ∧
      Rivals (wave (U p) (U q)) (wave (U p) (-(U q))) ∧
      Menu.skew (U p) (U q) = c • Menu.skew (U x) (U y) := by
  obtain ⟨z,e,v⟩ := perpendicular h
  obtain ⟨s,u,f⟩ := scaled (v := U x) (fun r => h (by rw [r,skew_zero]))
  obtain ⟨t,w,g⟩ := scaled (v := U z) (fun r => h (by rw [←v,r,map_zero]))
  obtain ⟨l,k,o⟩ := Menu.orthogonal f g (by rw [dot_scale,map_smul,e,smul_zero,smul_zero])
  refine ⟨s • x,t • z,s*t,mul_ne_zero u w,?_⟩
  rw [map_smul,map_smul]
  exact ⟨⟨conj_wave _ _,l,k,o,Menu.distinct l o⟩,
    by rw [left_scale,map_smul,v,mul_smul]⟩

assert_kernel_only orthogonalize
end
end TetraStereo.Clar.Six.Bethe
