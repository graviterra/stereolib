import TetraStereo.Combinatorics.UniversalMolClarSixCurvePencil

/-! # A maximal-rank slice contains the other slice of its kernel
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]

abbrev dim (A : V →ₗ[ℂ] W) := Module.finrank ℂ (LinearMap.range A)

omit [FiniteDimensional ℂ V] in
theorem augment (A : V →ₗ[ℂ] W) {w : W} (n : w ∉ LinearMap.range A) :
    Function.Injective ((LinearMap.range A).subtype.coprod ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight w)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,t⟩ h
  change (u : W) + t • w = 0 at h
  have z : t = 0 := by
    by_contra d
    exact n (((LinearMap.range A).smul_mem_iff d).mp ((eq_neg_of_add_eq_zero_right h).symm ▸
      (LinearMap.range A).neg_mem u.property))
  subst t
  rw [zero_smul,add_zero] at h
  exact Prod.ext (Subtype.ext h) rfl

theorem rise (A B : V →ₗ[ℂ] W) {y : V} (h : A y = 0) (n : B y ∉ LinearMap.range A) :
    ∃ t : ℕ, 0 < t ∧ dim A < dim ((t : ℂ) • A + B) := by
  obtain ⟨R,e⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let F := (LinearMap.range A).subtype.coprod ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (B y))
  let G := (B.comp R).comp (LinearMap.fst ℂ (LinearMap.range A) ℂ)
  obtain ⟨t,g,i⟩ := pencil (augment A n) G
  let Y := (t : ℂ) • A + B
  let Z := (t : ℂ) • F + G
  have m (v) : Z v ∈ LinearMap.range Y := by
    obtain ⟨u,w⟩ := v
    have k : A (R u) = u := congrArg Subtype.val (DFunLike.congr_fun e u)
    refine ⟨R u + (t : ℂ) • w • y,?_⟩
    change (t : ℂ) • A _ + B _ = (t : ℂ) • ((u : W) + w • B y) + B (R u)
    rw [map_add,map_smul,map_smul,h,smul_zero,smul_zero,add_zero,k,map_add,
      map_smul,map_smul,smul_add,add_comm (B _),←add_assoc]
  have j : Function.Injective (Z.codRestrict (LinearMap.range Y) m) :=
    fun _ _ h => i (congrArg Subtype.val h)
  have b := finrank_le_finrank_of_injective j
  rw [Module.finrank_prod,Module.finrank_self] at b
  exact ⟨t,g,b⟩

assert_kernel_only rise
end
end TetraStereo.Clar.Six.Curve
