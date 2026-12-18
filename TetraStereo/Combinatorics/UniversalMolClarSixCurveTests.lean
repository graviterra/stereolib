import TetraStereo.Combinatorics.UniversalMolClarSixCurveMaximal

/-! # A short separating subfamily on every finite-dimensional subspace
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem sample_kernel (D : Submodule ℂ V) (f : ℕ → V →ₗ[ℂ] ℂ)
    (s : ∀ x ∈ D, (∀ i, f i x = 0) → x = 0) :
    ∃ T : Finset ℕ, T.card ≤ Module.finrank ℂ D ∧
      ∀ x ∈ D, (∀ i ∈ T, f i x = 0) → x = 0 := by
  generalize h : Module.finrank ℂ D = n
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases d : ∀ x ∈ D, x = (0 : V)
    · exact ⟨∅,by simp,fun x e _ => d x e⟩
    push Not at d
    obtain ⟨x,e,m⟩ := d
    obtain ⟨j,p⟩ := not_forall.mp (fun k => m (s x e k))
    let U := D ⊓ LinearMap.ker (f j)
    have a : U < D := lt_of_le_not_ge inf_le_left fun l => p (LinearMap.mem_ker.mp (l e).2)
    have b := Submodule.finrank_lt_finrank_of_lt a
    rw [h] at b
    obtain ⟨T,t,z⟩ := ih _ b U (fun y u => s y u.1) rfl
    refine ⟨insert j T,(card_insert_le _ _).trans (by omega),?_⟩
    intro y u v
    exact z y ⟨u,LinearMap.mem_ker.mpr (v _ (mem_insert_self _ _))⟩
      fun i g => v _ (mem_insert_of_mem g)

omit [FiniteDimensional ℂ V] in
def knot (G : V →ₗ[ℂ] ℂ → ℂ) (i : ℕ) : V →ₗ[ℂ] ℂ :=
  (LinearMap.proj (i : ℂ)).comp G

omit [FiniteDimensional ℂ V] in
def silent (G : V →ₗ[ℂ] ℂ → ℂ) (T : Finset ℕ) : Submodule ℂ V where
  carrier := {x | ∀ i ∈ T, G x i = 0}
  zero_mem' := by intro i _; simp
  add_mem' {x y} h k := by intro i m; simp [h i m,k i m]
  smul_mem' c x h := by intro i m; simp [h i m]

assert_kernel_only sample_kernel
end
end TetraStereo.Clar.Six.Curve
